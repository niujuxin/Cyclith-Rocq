.DEFAULT_GOAL := all

ROCQ ?= $(shell command -v rocq 2>/dev/null || echo rocq)
JOBS ?= $(shell nproc 2>/dev/null | awk '{print ($$1 > 8 ? 8 : $$1)}')
ifeq ($(strip $(JOBS)),)
JOBS := 4
endif
SUBMAKE_JOBS = $(if $(filter -j% --jobserver%,$(MAKEFLAGS)),,-j$(JOBS))
COQBIN_ARG := $(if $(findstring /,$(ROCQ)),COQBIN=$(dir $(ROCQ)),)

# External Slang dependency (pre-installed under SLANG_PREFIX, or uninstalled build tree via SLANG_SRC + SLANG_BUILD)
CXX ?= c++
CXXFLAGS ?= -O0 -g0
ifneq ($(strip $(SLANG_SRC)),)
  ifndef SLANG_BUILD
    $(error SLANG_BUILD must be set when SLANG_SRC is set)
  endif
  SLANG_BUILD_MIMALLOC := $(wildcard $(SLANG_BUILD)/lib/libmimalloc.a)
  SLANG_CPPFLAGS ?= -DSLANG_STATIC_DEFINE -DSLANG_BOOST_SINGLE_HEADER $(if $(SLANG_BUILD_MIMALLOC),-DSLANG_USE_MIMALLOC,) -I$(SLANG_SRC)/include -I$(SLANG_SRC)/external -I$(SLANG_BUILD)/source -I$(SLANG_BUILD)/_deps/fmt-src/include
  SLANG_LIBS ?= $(SLANG_BUILD)/lib/libsvlang.a $(SLANG_BUILD)/lib/libfmt.a $(if $(SLANG_BUILD_MIMALLOC),$(SLANG_BUILD_MIMALLOC) -lrt -latomic,)
  SLANG_LIB_DEPS := $(SLANG_BUILD)/lib/libsvlang.a $(SLANG_BUILD)/lib/libfmt.a $(SLANG_BUILD_MIMALLOC)
else
  SLANG_PREFIX ?= /usr/local
  SLANG_LIBDIR ?= $(if $(wildcard $(SLANG_PREFIX)/lib/libsvlang.*),$(SLANG_PREFIX)/lib,$(if $(wildcard $(SLANG_PREFIX)/lib64/libsvlang.*),$(SLANG_PREFIX)/lib64,$(SLANG_PREFIX)/lib))
  SLANG_STATIC_FLAGS := $(if $(wildcard $(SLANG_LIBDIR)/libsvlang.a),$(if $(wildcard $(SLANG_LIBDIR)/libsvlang.so),,-DSLANG_STATIC_DEFINE),)
  SLANG_BOOST_FLAGS := $(if $(wildcard $(SLANG_PREFIX)/include/boost_unordered.hpp),-DSLANG_BOOST_SINGLE_HEADER,)
  SLANG_MIMALLOC_LIB := $(wildcard $(SLANG_LIBDIR)/libmimalloc.*)
  SLANG_MIMALLOC_INC := $(firstword $(wildcard $(SLANG_PREFIX)/include/mimalloc*))
  SLANG_MIMALLOC_FLAGS := $(if $(SLANG_MIMALLOC_LIB),-DSLANG_USE_MIMALLOC $(if $(SLANG_MIMALLOC_INC),-I$(SLANG_MIMALLOC_INC),),)
  SLANG_MIMALLOC_LIBS := $(if $(SLANG_MIMALLOC_LIB),-lmimalloc -lrt -latomic,)
  COMMA := ,
  SLANG_RPATH := $(if $(wildcard $(SLANG_LIBDIR)/libsvlang.so),-Wl$(COMMA)-rpath$(COMMA)$(SLANG_LIBDIR),)
  SLANG_CPPFLAGS ?= $(SLANG_STATIC_FLAGS) $(SLANG_BOOST_FLAGS) $(SLANG_MIMALLOC_FLAGS) -I$(SLANG_PREFIX)/include
  SLANG_LIBS ?= -L$(SLANG_LIBDIR) $(SLANG_RPATH) -lsvlang -lfmt $(SLANG_MIMALLOC_LIBS)
  SLANG_LIB_DEPS :=
endif
CPPFLAGS += -Isrc/elaborator -Ibuild $(SLANG_CPPFLAGS)
ELAB_SOURCES := $(sort $(wildcard src/elaborator/*.cpp))
ELAB_OBJECTS := $(patsubst src/elaborator/%.cpp,build/elaborator/%.o,$(ELAB_SOURCES))

FLAGS := -Q theories Cyclith -Q tests/unit CyclithTests
SOURCES := $(shell sed -n '/\.v$$/p' _CoqProject)
THEORIES := $(filter theories/%,$(SOURCES))
MODULES := $(subst /,.,$(patsubst tests/unit/%,CyclithTests/%,$(patsubst theories/%,Cyclith/%,$(SOURCES:.v=))))

TIME ?= $(if $(wildcard /usr/bin/time),/usr/bin/time -f 'VERIFY $@ %e s %M KiB',)
export ROCQ
override export PYTHONOPTIMIZE := 0

.PHONY: all theories elaborator test audit integration-test verify clean FORCE

all: theories elaborator

Makefile.coq: _CoqProject
	$(ROCQ) makefile --no-rocq-package-warning -f _CoqProject -o Makefile.coq

theories: Makefile.coq
	+$(TIME) $(MAKE) $(SUBMAKE_JOBS) -f Makefile.coq $(COQBIN_ARG) $(THEORIES:.v=.vo)

elaborator: build/slang-elaborator
	python3 -B src/cyclith/build_identity.py "$(CXX)" "$(CXXFLAGS)" "$(SLANG_LIBS)"

build/config: FORCE
	@mkdir -p build
	@printf '%s\n' '$(CXX) $(CXXFLAGS) $(CPPFLAGS) $(SLANG_LIBS)' > build/config.new
	@cmp -s build/config.new $@ || cp build/config.new $@

build/generated/schema_table.hpp: src/schema/constructors.json src/schema/emit_cpp_schema.py
	python3 -B src/schema/emit_cpp_schema.py $@

build/elaborator/%.o: src/elaborator/%.cpp build/config build/generated/schema_table.hpp
	@mkdir -p $(dir $@)
	$(CXX) -std=c++20 $(CXXFLAGS) $(CPPFLAGS) -MMD -MP -c $< -o $@

build/slang-elaborator: $(ELAB_OBJECTS) $(SLANG_LIB_DEPS)
	$(CXX) $(CXXFLAGS) $(ELAB_OBJECTS) $(SLANG_LIBS) -pthread -ldl -o $@.new
	mv $@.new $@

test: all Makefile.coq
	+$(TIME) $(MAKE) $(SUBMAKE_JOBS) -f Makefile.coq $(COQBIN_ARG) $(SOURCES:.v=.vo)

audit: test
	@if grep -rnE --include='*.v' '\b(Admitted|Axioms?|Parameters?|Conjectures?|admit|Abort|Hypothesis|Hypotheses)\b' theories tests; then exit 1; else test $$? -eq 1; fi
	$(TIME) $(ROCQ) check -silent -bytecode-compiler yes $(FLAGS) $(MODULES)
	@echo "PASS recursive kernel check: $(words $(MODULES)) modules"

integration-test: test audit
	$(TIME) python3 -B tests/integration/run.py

verify: integration-test

clean:
	@if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq $(COQBIN_ARG) clean || true; fi
	rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d .coqdeps.d
	find theories tests -type f \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' -o -name '*.v.d' -o -name '.*.aux' \) -delete
	rm -f .lia.cache .nia.cache
	rm -rf build

-include $(ELAB_OBJECTS:.o=.d)
