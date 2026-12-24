#!/usr/bin/env python3
"""Serial external Icarus smoke checks; generated simulation stays outside RTL."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import shutil
import time
import re

ROOT = Path(__file__).resolve().parent
# Each CASES tuple: DUT, declarations, connections, stimulus/checks.
CASES = {
    'expressions/context': ('context_width', 'reg [1:0] a,b; wire [1:0] n; wire [2:0] w;',
                   'a,b,n,w', 'a=3;b=1; #1; if(n!==0 || w!==4) $fatal;'),
    'expressions/signed': ('signed_value', 'reg signed [1:0] a; wire signed [2:0] e; wire signed [1:0] s;',
                  'a,e,s', "a=2'b11; #1; if(e!==3'b111 || s!==2'b11) $fatal;"),
    'control/order': ('comb_order', 'reg [1:0] a; wire [1:0] y;', 'a,y',
                 'a=2; #1; if(y!==3) $fatal;'),
    'control/priority': ('comb_priority', 'reg sel; reg [1:0] a,b; wire [1:0] y;', 'sel,a,b,y',
                    'a=1;b=2;sel=0; #1; if(y!==1) $fatal; sel=1; #1; if(y!==2) $fatal;'),
    'assignments/old_value': ('nba_old', 'reg clk,rst; reg [1:0] d; wire [1:0] q,r;', 'clk,rst,d,q,r',
                     'clk=0;rst=1;d=0; #1;clk=1; #1;if(q!==0 || r!==0) $fatal;'
                     'clk=0;rst=0;d=1; #1;clk=1; #1;if(q!==1 || r!==0) $fatal;'
                     'clk=0;d=2; #1;clk=1; #1;if(q!==2 || r!==1) $fatal;'),
    'assignments/partial': ('nba_partial', 'reg clk,rst; reg [3:0] d; wire [3:0] q;', 'clk,rst,d,q',
                   'clk=0;rst=1;d=0; #1;clk=1; #1;if(q!==0) $fatal;'
                   'clk=0;rst=0;d=10; #1;clk=1; #1;if(q!==9) $fatal;'),
    'hierarchy/configuration': ('value_parameters', 'reg [1:0] a; wire [1:0] y,i;', 'a,y,i',
                       'a=2; #1;if(y!==3 || i!==2) $fatal;'),
    'hierarchy/instances': ('independent_instances', 'reg clk,rst,ea,eb; wire a,b;', 'clk,rst,ea,eb,a,b',
                      'clk=0;rst=1;ea=0;eb=0; #1;clk=1; #1;if({a,b}!==0) $fatal;'
                      'clk=0;rst=0;ea=1; #1;clk=1; #1;if({a,b}!==2) $fatal;'
                      'clk=0;ea=0;eb=1; #1;clk=1; #1;if({a,b}!==3) $fatal;'),
    'hierarchy/generate': ('generated_lanes', 'reg [1:0] a; wire [1:0] y;', 'a,y',
                     'a=2; #1;if(y!==1) $fatal;'),
    'hierarchy/generate_case': ('generated_case', 'reg [1:0] a; wire [1:0] y;', 'a,y',
                          'a=2; #1;if(y!==1) $fatal;'),
    'arrays_loops/arrays': ('array_index', 'reg [1:0][1:0] a; reg i; wire [1:0] y;', 'a,i,y',
                  'a=9;i=0; #1;if(y!==1) $fatal;i=1; #1;if(y!==2) $fatal;'),
    'arrays_loops/slices': ('indexed_slices', 'reg [3:0] a;reg [1:0] b;wire [1:0] u,d;', 'a,b,u,d',
                  'a=9;b=0; #1;if(u!==1 || d!==1) $fatal;b=2; #1;if(u!==2 || d!==2) $fatal;'),
    'arrays_loops/loops': ('finite_loop', 'reg [3:0] a;wire [1:0] y;', 'a,y',
                 'a=9; #1;if(y!==3) $fatal;a=0; #1;if(y!==0) $fatal;'),
    'arrays_loops/loop_nba': ('loop_nba', 'reg clk,rst;reg [3:0] a;wire [3:0] q;', 'clk,rst,a,q',
                    'clk=0;rst=1;a=0; #1;clk=1; #1;if(q!==0) $fatal;'
                    'clk=0;rst=0;a=9; #1;clk=1; #1;if(q!==9) $fatal;'),
    'arrays_loops/memory': ('tiny_memory', 'reg clk,rst,we,addr;reg [1:0] d;wire [1:0] s,a;',
                  'clk,rst,we,addr,d,s,a',
                  'clk=0;rst=1;we=0;addr=0;d=0; #1;clk=1; #1;if(s!==0 || a!==0) $fatal;'
                  'clk=0;rst=0;we=1;d=2; #1;clk=1; #1;if(s!==0 || a!==2) $fatal;'
                  'clk=0;we=0; #1;clk=1; #1;if(s!==2 || a!==2) $fatal;'
                  'clk=0;addr=1;we=1;d=3; #1;if(a!==0) $fatal;'
                  'clk=1; #1;if(s!==0 || a!==3) $fatal;'
                  'clk=0;we=0; #1;clk=1; #1;if(s!==3 || a!==3) $fatal;'
                  'clk=0;addr=0; #1;if(a!==2) $fatal;'
                  'clk=1; #1;if(s!==2 || a!==2) $fatal;'),
    'types_packages/record': ('typed_record', 'reg v;reg [1:0] d;wire [2:0] y;', 'v,d,y',
                  'v=1;d=2; #1;if(y!==6) $fatal;v=0;d=1; #1;if(y!==1) $fatal;'),
    'types_packages/function': ('pure_function', 'reg [1:0] a;wire [1:0] y;', 'a,y',
                    'a=3; #1;if(y!==0) $fatal;a=1; #1;if(y!==2) $fatal;'),
    'types_packages/package_user': ('package_user', 'reg [1:0] a;wire [1:0] y;', 'a,y',
                        'a=1; #1;if(y!==3) $fatal;a=2; #1;if(y!==0) $fatal;'),
    'control/casez': ('static_casez', 'reg [1:0] a;wire y;', 'a,y',
                 'for(integer i=0;i<4;i=i+1) begin a=i; #1;if(y!==(i>=2)) $fatal;end'),
    'expressions/divmod': ('divmod_small', 'reg [1:0] a,b;wire [1:0] q,r,sq,sr;', 'a,b,q,r,sq,sr',
                  'a=3;b=2; #1;if(q!==1 || r!==1) $fatal;'),
}

# Each variant tuple: label, parameter association, declarations, stimulus/checks.
# Connections and DUT sources are inherited; each variant gets its own wrapper.
VARIANTS = {
    'hierarchy/configuration': [
        ('named', '#(.W(1), .BIAS(0))', 'reg a; wire y; wire [1:0] i;',
         'a=1; #1;if(y!==1 || i!==1) $fatal;'),
        ('bias_two', '#(2, 2)', 'reg [1:0] a; wire [1:0] y,i;',
         'a=1; #1;if(y!==3 || i!==2) $fatal;'),
    ],
    'hierarchy/generate': [
        ('select_zero', '#(.SELECT(0))', 'reg [1:0] a; wire [1:0] y;',
         'a=2; #1;if(y!==2) $fatal;'),
    ],
    'hierarchy/generate_case': [
        ('mode_zero', '#(.MODE(0))', 'reg [1:0] a; wire [1:0] y;',
         'a=2; #1;if(y!==2) $fatal;'),
        ('mode_default', '#(.MODE(2))', 'reg [1:0] a; wire [1:0] y;',
         'a=2; #1;if(y!==0) $fatal;'),
    ],
}

# This top shares the source, but has a distinct wildcard-lookup obligation.
CASES['hierarchy/implicit'] = ('implicit_instances','reg clk,rst,en;wire q;', 'clk,rst,en,q',
    'clk=0;rst=1;en=0;#1;clk=1;#1;if(q!==0)$fatal;'
    'clk=0;rst=0;en=1;#1;clk=1;#1;if(q!==1)$fatal;'
    'clk=0;en=0;#1;clk=1;#1;if(q!==1)$fatal;')


def vectors(declarations, rows):
    """Independent Python expected values, rendered as exact SV comparisons."""
    return declarations, ''.join(assign + ' #1; ' + ''.join(
        f'if ({name} !== {width}\'d{value % (1 << width)}) '
        f'$fatal(1,"{name} vector {index}");' for name, width, value in expected)
        for index, (assign, expected) in enumerate(rows))


def add(case, top, decl, ports, rows):
    decl, checks = vectors(decl, rows)
    CASES[case] = (top, decl, ports, checks)


add('expressions/integral', 'integral_values',
    'reg [3:0] a;wire [63:0] w;wire [15:0] v;wire ok;', 'a,w,v,ok',
    [(f'a={a};', [('w',64, (1<<32)+1),('v',16,0xf0f9^a),('ok',1,1)]) for a in range(16)])
rows=[]
for a in range(8):
    for b in range(8):
        signed=a if a<4 else a-8
        predicates=sum(int(v)<<k for k,v in enumerate([a!=b,a==b,a>=b,a>b,a<=b,a<b]))
        parity=a.bit_count()%2
        red=sum(int(v)<<k for k,v in enumerate([not parity,parity,a==0,a!=0,a!=7,a==7]))
        vals=[a*b,a-b,-a,~a,a&b,a|b,a^b,a<<b,a>>b,signed>>b,a if a else b]
        names=['p','s','n','iv','ba','bo','bx','sl','sr','ar','t']
        rows.append((f'a={a};b={b};',[(n,6 if n=='p' else 3,v) for n,v in zip(names,vals)]+
                     [('pr',6,predicates),('red',6,red),('lay',6,((a&1)<<5)|((a>>1)<<3)|(7 if b&1 else 0))]))
add('expressions/operators','integral_ops','reg [2:0] a,b;wire [5:0] p,pr,red,lay;wire [2:0] s,n,iv,ba,bo,bx,sl,sr,ar,t;',
    'a,b,p,s,n,iv,ba,bo,bx,sl,sr,ar,t,pr,red,lay',rows)
add('expressions/conversions','conversions',
    'reg [7:0] a,b;wire [7:0] n;wire [8:0] w,s,u,t;wire [3:0] tr;wire [2:0] l;',
    'a,b,n,w,s,u,tr,t,l',
    [(f'a={a};b={b};',[('n',8,a+b),('w',9,a+b),('s',9,a if a<128 else a-256),
       ('u',9,a),('tr',4,a),('t',9,a if a<128 else a-256),
       ('l',3,(int(not a)<<2)|(int(bool(a and b))<<1)|int(bool(a or b)))])
     for a in [0,1,127,128,255] for b in [0,1,127,128,255]])
add('expressions/queries','integral_queries','reg [3:0] a;wire [31:0] c,s,k;wire o,z;', 'a,c,o,z,s,k',
    [(f'a={a};',[('c',32,a.bit_count()),('o',1,a.bit_count()==1),('z',1,a.bit_count()<=1),
                 ('s',32,64),('k',32,32210)]) for a in range(16)])
add('control/control','blocking_control','reg [3:0] a,b;reg sel;wire [3:0] y;wire [1:0] t;', 'a,b,sel,y,t',
    [(f'a={a};b={b};sel={s};',[('y',4,(b if a&1 else a) if s else (((((b&3)<<2)|(b>>2))+1)&15)^5),
                             ('t',2,2 if a%4==0 else 1 if a%4 in (1,2) else 0)])
     for a in range(16) for b in range(16) for s in range(2)])
add('control/processes','comb_processes','reg [1:0] a;wire [1:0] y,z;', 'a,y,z',
    [(f'a={a};',[('y',2,((a+1)&3)^2),('z',2,((a+1)&3)^2)]) for a in range(4)])
# Icarus disagreed with left-to-right priority for overlapping concat leaves.
# Keep leaves disjoint here; separate NBAs test ordered overlap.
add('assignments/capture','captured_targets','reg clk,rst,en;reg [3:0] d;wire [3:0] q;wire [1:0] r;',
    'clk,rst,en,d,q,r', [('clk=0;rst=1;en=0;d=0;#1;clk=1;', [('q',4,0),('r',2,0)])]+
    [(f'clk=0;rst=0;en=1;d={d};#1;clk=1;', [('q',4,(d&8)|((d&3)<<1)|(d&1)),('r',2,d+1)])
     for d in range(16)]+[('clk=0;en=0;d=0;#1;clk=1;',[('q',4,15),('r',2,0)])])
add('arrays_loops/shape','array_shapes',
    'reg [0:1][2:0] a;wire [5:0] y;wire [31:0] d,u,b,s,l,r,h,lo,i,l2,r2,i2;',
    'a,y,d,u,b,s,l,r,h,lo,i,l2,r2,i2',
    [(f'a={a};',[(n,32,v) for n,v in zip(['d','u','b','s','l','r','h','lo','i','l2','r2','i2'],
                                      [2,1,6,2,0,1,1,0,-1,2,0,1])]+[('y',6,a)]) for a in range(64)])
add('arrays_loops/whole','whole_arrays','reg [3:0] a;wire [3:0] y;', 'a,y',
    [(f'a={a};',[('y',4,a)]) for a in range(16)])
add('arrays_loops/nested','nested_loops','reg [3:0] a;reg [1:0] n;wire [3:0] y,t;', 'a,n,y,t',
    [(f'a={a};n={n};',[('y',4,a),('t',4,2*n)]) for a in range(16) for n in range(4)])
rows=[('clk=0;rst=1;wa=0;wb=0;aa=0;ab=0;ra=0;rb=1;maska=0;maskb=0;da=0;db=0;#1;clk=1;',
       [('qa',4,0),('qb',4,0)])]
mem=[0,0]
for aa in range(2):
    for ab in range(2):
        for ma in range(4):
            for mb in range(4):
                for i in range(2):
                    mask=3<<(2*i)
                    if ma>>i&1: mem[aa]=(mem[aa]&~mask)|(9&mask)
                    if mb>>i&1: mem[ab]=(mem[ab]&~mask)|(6&mask)
                rows.append((f'clk=0;rst=0;wa=1;wb=1;aa={aa};ab={ab};maska={ma};maskb={mb};da=9;db=6;#1;clk=1;',
                             [('qa',4,mem[0]),('qb',4,mem[1])]))
add('arrays_loops/byte_ports','byte_ports',
    'reg clk,rst,wa,wb,aa,ab,ra,rb;reg [1:0] maska,maskb;reg [3:0] da,db;wire [3:0] qa,qb;',
    'clk,rst,wa,wb,aa,ab,ra,rb,maska,maskb,da,db,qa,qb',rows)
rows=[]
# Enumerate every length-four push/pop trace from reset (4^4), not random traffic.
for trace in range(256):
    rows.append(('clk=0;rst=1;push=0;pop=0;d=0;#1;clk=1;', [('c',2,0),('f',1,0),('e',1,1)]))
    queue=[]
    for step in range(4):
        cmd=(trace>>(2*step))&3
        put=bool(cmd&2) and len(queue)<2
        get=bool(cmd&1) and bool(queue)
        if get: queue.pop(0)
        if put: queue.append(step%4)
        expected=[('c',2,len(queue)),('f',1,len(queue)==2),('e',1,len(queue)==0)]
        if queue: expected.append(('q',2,queue[0]))
        rows.append((f'clk=0;rst=0;push={cmd>>1};pop={cmd&1};d={step%4};#1;clk=1;',expected))
add('arrays_loops/fifo','tiny_fifo','reg clk,rst,push,pop;reg [1:0] d;wire [1:0] q,c;wire f,e;',
    'clk,rst,push,pop,d,q,f,e,c',rows)
add('types_packages/aggregate','aggregate_layout','reg [3:0] a;wire [4:0] y;wire [31:0] b;', 'a,y,b',
    [(f'a={a};',[('y',5,(16 if a else 0)|a),('b',32,5)]) for a in range(16)])
add('types_packages/constant','constant_function','reg [1:0] a;wire [2:0] y;wire [31:0] w;', 'a,y,w',
    [(f'a={a};',[('y',3,a+2),('w',32,2)]) for a in range(4)])
add('hierarchy/composed','combined_core','reg clk,rst,en;reg [3:0] a;wire [3:0] q;', 'clk,rst,en,a,q',
    [('clk=0;rst=1;en=0;a=0;#1;clk=1;',[('q',4,0)])]+
    [(f'clk=0;rst=0;en=1;a={a};#1;clk=1;',
      [('q',4,((((a>>2)^2)+1)&3)*4+((a&3)^2))]) for a in range(16)]+
    [('clk=0;en=0;a=0;#1;clk=1;',[('q',4,9)])])

# Strengthen existing fixtures instead of cloning their semantic obligations.
for case, decl, rows in [
 ('expressions/context', CASES['expressions/context'][1], [(f'a={a};b={b};',[('n',2,a+b),('w',3,a+b)]) for a in range(4) for b in range(4)]),
 ('expressions/signed', CASES['expressions/signed'][1], [(f'a={a};',[('e',3,a if a<2 else a-4),('s',2,(a if a<2 else a-4)>>1)]) for a in range(4)]),
 ('expressions/divmod', CASES['expressions/divmod'][1], [(f'a={a};b={b};',[('q',2,a//b),('r',2,a%b),
    ('sq',2,int((a if a<2 else a-4)/(b if b<2 else b-4))),
    ('sr',2,(a if a<2 else a-4)-int((a if a<2 else a-4)/(b if b<2 else b-4))*(b if b<2 else b-4))])
    for a in range(4) for b in range(1,4)]),
 ('arrays_loops/arrays', CASES['arrays_loops/arrays'][1], [(f'a={a};i={i};',[('y',2,a>>(2*i))]) for a in range(16) for i in range(2)]),
 ('arrays_loops/slices', CASES['arrays_loops/slices'][1], [(f'a={a};b={b};',[('u',2,a>>b),('d',2,a>>b)]) for a in range(16) for b in (0,2)]),
 ('types_packages/function', CASES['types_packages/function'][1], [(f'a={a};',[('y',2,a+1)]) for a in range(4)]),
]:
    top, _, ports, _ = CASES[case]
    _, checks = vectors(decl, rows)
    CASES[case] = (top, decl, ports, checks)


def temporary_directory():
    return tempfile.TemporaryDirectory(prefix='cyclith-corpus-')


# (top, external result, diagnostic substring, profile classification/reason).
# External simulation acceptance is not Cyclith profile acceptance.
NEGATIVES = {
 'implicit_net': ('implicit_net',0,'implicit definition','excluded: implicit net'),
 'latch': ('latch_case',0,'','excluded: incomplete combinational assignment'),
 'async_reset': ('async_reset',0,'','excluded: asynchronous reset'),
 'initial': ('initial_case',0,'','excluded: simulation initial'),
 'casex': ('casex_case',0,'','excluded: casex'),
 'two_clocks': ('two_clocks',0,'','excluded: incompatible clocks'),
 'localparam_override': ('localparam_override',0,'parameter N not found','invalid configuration: localparam override (Icarus warns only)'),
 'missing_port': ('missing_port',1,'did not find','invalid binding: wildcard name absent'),
 'missing_package': ('missing_package',1,'syntax error','invalid visibility: package missing'),
 'duplicate_field': ('duplicate_field',0,'','invalid type: duplicate field (Icarus accepts, diagnostic gap)'),
 'pattern': ('aggregate_pattern',1,'syntax error','tool limitation: named/default pattern, cross-check sv2v'),
 'qualifier': ('qualifier_overlap',0,'','open contract: unique overlap; compile is not qualifier validation'),
}


def run_negative(name, temp):
    top, fail, diagnostic, reason = NEGATIVES[name]
    source=ROOT/'negative'/f'{name}.sv'
    p=subprocess.run(['iverilog','-g2012','-Wall','-s',top,'-o',str(temp/'negative'),str(source)],
                     capture_output=True,text=True,timeout=20)
    text=p.stdout+p.stderr
    if bool(p.returncode)!=bool(fail) or diagnostic not in text:
        raise RuntimeError(f'{name}: unexpected external outcome {p.returncode}: {text}')
    if name=='async_reset':
        # Reuse the boundary DUT, but actually distinguish asynchronous event
        # behavior from synchronous reset. This is not a Cyclith cycle contract.
        tb=temp/'async_reset_tb.sv'
        sim=temp/'async_reset_sim'
        tb.write_text('module tb;reg clk,rst,d;wire q;async_reset dut(.clk(clk),.rst(rst),.d(d),.q(q));'
                      'initial begin clk=0;rst=1;d=1;'
                      '#1;if(q!==1\'bx)$fatal(1,"power-up must remain unassigned X");'
                      'clk=1;#1;if(q!==1)$fatal(1,"clock must load nonreset value");'
                      'clk=0;#1;rst=0;#1;'
                      'if(q!==0)$fatal(1,"between-edge assertion must clear");'
                      'rst=1;#1;if(q!==0)$fatal(1,"deassertion must not load d");'
                      'clk=1;#1;if(q!==1)$fatal(1,"next edge must resume loading");'
                      '$display("PASS negative/async_reset/events: power-up X, assertion, deassertion, recovery");'
                      '$finish;end endmodule')
        subprocess.run(['iverilog','-g2012','-Wall','-s','tb','-o',str(sim),str(source),str(tb)],
                       check=True,timeout=20)
        subprocess.run(['vvp',str(sim)],check=True,timeout=20)
    if name=='pattern' and shutil.which('sv2v'):
        converted=subprocess.run(['sv2v',str(source)],capture_output=True,text=True,check=True,timeout=20)
        v=temp/'converted.v';v.write_text(converted.stdout)
        tb=temp/'pattern_tb.sv'
        tb.write_text('module tb;reg a;wire [2:0] y;aggregate_pattern dut(.a(a),.y(y));'
                      'initial begin a=0;#1;if(y!==0)$fatal;a=1;#1;if(y!==4)$fatal;$finish;end endmodule')
        subprocess.run(['iverilog','-g2012','-s','tb','-o',str(temp/'converted'),str(v),str(tb)],check=True,timeout=20)
        subprocess.run(['vvp',str(temp/'converted')],check=True,timeout=20)
        print('CROSSCHECK pattern: sv2v translation + Icarus vectors 0,1 PASS (extra translation trust)')
    elif name=='pattern':
        print('SKIP pattern crosscheck: sv2v unavailable')
    print(f'OBSERVED negative/{name}: {reason}; external simulation only')


def run(case, temp):
    top, decl, ports, stimulus = CASES[case]
    sources = [ROOT / (case + '.sv')]
    if case=='hierarchy/implicit':
        sources=[ROOT/'hierarchy/instances.sv']
    if case in ('types_packages/package_user','hierarchy/composed'):
        sources.insert(0, ROOT / 'types_packages/constants.sv')
    common = ['iverilog', '-g2012', '-Wall']
    subprocess.run(common + ['-s', top, '-o', str(temp / 'lint')] +
                   list(map(str, sources)), check=True, timeout=20)
    variants = [('default', '', decl, stimulus)] + VARIANTS.get(case, [])
    for label, parameters, declarations, checks in variants:
        tb = temp / f'{label}.sv'
        sim = temp / label
        tb.write_text(f'module tb; {declarations} {top} {parameters} dut({ports}); '
                      f'initial begin {checks} $display("PASS {case}/{label}"); '
                      '$finish; end endmodule\n')
        subprocess.run(common + ['-s', 'tb', '-o', str(sim)] +
                       list(map(str, sources)) + [str(tb)], check=True, timeout=20)
        subprocess.run(['vvp', str(sim)], check=True, timeout=20)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('case', nargs='?', choices=sorted(CASES)+['negative/'+n for n in NEGATIVES])
    args = parser.parse_args()
    for tool in ('iverilog', 'vvp'):
        if shutil.which(tool) is None:
            raise SystemExit(
                f'error: {tool} not found on PATH (install Icarus Verilog to run corpus smoke checks)'
            )
    start=time.monotonic()
    with temporary_directory() as directory:
        selected=[args.case] if args.case else list(CASES)+['negative/'+n for n in NEGATIVES]
        for case in selected:
            if case.startswith('negative/'):
                run_negative(case.split('/')[1],Path(directory))
            else:
                run(case, Path(directory))
    boundary_count=sum(c.startswith('negative/') for c in selected)
    event_count=int('negative/async_reset' in selected)
    selected=[c for c in selected if c in CASES]
    print(f'SUMMARY {len(selected)} positive cases, {sum(1+len(VARIANTS.get(c,[])) for c in selected)} positive wrappers, '
          f'{boundary_count} boundary observations, {event_count} boundary event wrapper; '
          f'{time.monotonic()-start:.2f}s; external simulation only')
