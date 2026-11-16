#!/usr/bin/env python3
"""Generate palette-motion controls and exact seven-vertex strip adapters.

The core fields are constructed from spare-colour exchanges and affine
geometric layers. Every selection keeps one common field for all three
ports. Adapter discovery is finite column reachability, with independent
edge checks. The output contains only short controls and adapter columns;
no whole-junction field is stored.
"""
from pathlib import Path
from itertools import permutations,product
from collections import defaultdict,deque
import json,networkx as nx,re,argparse,hashlib
parser=argparse.ArgumentParser(description='Generate short palette controls and exact strip adapters without a search solver.')
parser.add_argument('--source',type=Path,default=Path('lean/fourcolor-classical/MettapediaFourColor'))
parser.add_argument('--output',type=Path,required=True)
parser.add_argument('--receipt',type=Path)
args=parser.parse_args()
geometry_keys=('pointWord','edgeWord','sectorWord','portWord','phaseWord','offsetWord')
geometry_pattern=r'def ('+'|'.join(geometry_keys)+r') : ℕ := (\d+)'
scalar={name:int(value) for name,value in re.findall(
    geometry_pattern,(args.source/'JunctionFiveData.lean').read_text())}
assert set(scalar)==set(geometry_keys)
def digit(base,word,index):return word//base**index%base
WORDS=[tuple(map(int,w)) for w in re.findall(r'\| \d+ => "([0-3]{21})"',(args.source/'JunctionStripPatterns.lean').read_text())]
assert len(WORDS)==13
points=[]
for v in range(97):
    p=digit(1024,scalar['pointWord'],v);points.append((p%32-8,p//32-8))
edges=[(digit(16384,scalar['edgeWord'],i)%128,digit(16384,scalar['edgeWord'],i)//128) for i in range(249)]
sector=[digit(4,scalar['sectorWord'],v) for v in range(97)]
ports=[[digit(128,scalar['portWord'],7*p+j) for j in range(7)] for p in range(3)]
G=nx.Graph();G.add_nodes_from(range(97));G.add_edges_from(edges)
domains=[{v for v in G if sector[v]==k} for k in range(3)]
dist=[nx.multi_source_dijkstra_path_length(G,D,weight=None) for D in domains]
hues=[(x+2*y)%3 for x,y in points];assert all(hues[u]!=hues[v] for u,v in edges)
for v,(x,y) in enumerate(points):
    ranks=[min(3,max(0,x+3,x+y+3)),min(3,max(0,3-y,3-x-y)),min(3,max(0,3-x,y+3))]
    assert ranks==[min(3,dist[k][v]) for k in range(3)],(v,points[v],ranks,[dist[k][v] for k in range(3)])

P=list(permutations(range(3)));Q=list(permutations(range(4)))
phase_of_state=[0,1,1,2,2,3,3,3,4,4,4,5,5]
directions=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
axes=[]
for p in range(3):
    v,w=points[ports[p][0]],points[ports[p][1]];b=(w[0]-v[0],w[1]-v[1]);axes.append(directions[(directions.index(b)-1)%6])
def bridge(a,b):return all(a[y]!=b[y] for y in range(7)) and all(a[y+1]!=b[y] for y in range(6))
paths={}
for initial in Q:
    distances={initial:0};queue=deque([initial]);previous=defaultdict(list)
    while queue:
        current=queue.popleft()
        for a in range(3):
            target=list(current);target[a],target[3]=target[3],target[a];target=tuple(target)
            if target not in distances:distances[target]=distances[current]+1;queue.append(target)
            if distances[target]==distances[current]+1:previous[target].append((current,a))
    def visit(target):
        if target==initial:return [([initial],[])]
        return [(route+[target],word+[a]) for before,a in previous[target] for route,word in visit(before)]
    for target in Q:
        if distances[target]<=3:paths[initial,target]=visit(target)

reverse_cache={};adapter_cache={}
def adapter(phase,start,goal):
    key=(phase,start,goal)
    if key in adapter_cache:return adapter_cache[key]
    if phase not in reverse_cache:
        columns=[]
        for x in range(3):
            columns.append([(x,)+inner+(phase[x],) for inner in product(range(4),repeat=5)
                if all(a!=b for a,b in zip((x,)+inner,inner+(phase[x],)))])
        reverse={}
        for x in range(3):
            for c in columns[x]:reverse[x,c]=[((x-1)%3,p) for p in columns[(x-1)%3] if bridge(p,c)]
        reverse_cache[phase]=reverse
    reverse=reverse_cache[phase]
    pending=deque([(0,goal)]);following={(0,goal):None};found=None
    while pending:
        u=pending.popleft()
        if u==(0,start):found=u;break
        for v in reverse[u]:
            if v not in following:following[v]=u;pending.append(v)
    result=None
    if found is not None:
        result=[found[1]]
        while following[found] is not None:found=following[found];result.append(found[1])
        assert result[0]==start and result[-1]==goal and (len(result)-1)%3==0
        assert all(bridge(a,b) for a,b in zip(result,result[1:]))
    adapter_cache[key]=result
    return result

records=[]
for a,b in product(range(6),repeat=2):
    fixed=[P[0]+(3,),P[a]+(3,),P[b]+(3,)]
    choices=[]
    for centre in Q:
        menus=[paths.get((p,centre),[]) for p in fixed]
        if not all(menus):continue
        for routes in product(*menus):
            field=[]
            for v in G:
                near=[k for k in range(3) if dist[k][v]<len(routes[k][0])-1];assert len(near)<=1
                palette=centre if not near else routes[near[0]][0][dist[near[0]][v]]
                field.append(palette[hues[v]])
            assert all(field[u]!=field[v] for u,v in edges)
            choices.append((field,[w for r,w in routes],centre))
    norms=[]
    for p in range(3):
        h0=hues[ports[p][0]];ax,ay=axes[p];da=(ax+2*ay)%3
        left=fixed[sector[ports[p][0]]];right=fixed[sector[ports[p][6]]]
        origin=tuple(left[(h0+x*da)%3] for x in range(3))
        phase=tuple(origin.index(right[(h0+x*da)%3]) for x in range(3))
        norms.append((origin,phase))
    def normalize(p,word):
        origin,_=norms[p];return tuple(3 if c==3 else origin.index(c) for c in word)
    def expected(ctx,s,p):
        sigma=ctx//36
        if p==0:
            base=fixed[sector[ports[p][6]]]
            return tuple(3 if (c:=WORDS[s][7*((sigma-2)%3)+6-j])==3 else base[(sigma-c)%3] for j in range(7))
        base=fixed[sector[ports[p][0]]]
        return tuple(3 if (c:=WORDS[s][14+j])==3 else base[c] for j in range(7))
    for sigma in range(3):
        ctx=36*sigma+6*a+b;phases=[digit(8,scalar['phaseWord'],3*ctx+p) for p in range(3)]
        admitted=[[s for s in range(13) if phase_of_state[s]==phases[p]] for p in range(3)]
        for s in admitted[0]:
            best=None
            for field,words,centre in choices:
                goal=normalize(0,expected(ctx,s,0));start=normalize(0,[field[v] for v in ports[0]])
                first=adapter(norms[0][1],start,goal)
                if first is None:continue
                outgoing=[];curves=[first]
                for p in (1,2):
                    options=[];start=normalize(p,[field[v] for v in ports[p]])
                    for t in admitted[p]:
                        curve=adapter(norms[p][1],start,normalize(p,expected(ctx,t,p)))
                        if curve is not None:options.append((len(curve),t,curve))
                    if not options:break
                    _,t,curve=min(options);outgoing.append(t);curves.append(curve)
                if len(outgoing)!=2:continue
                score=sum(len(c)-1 for c in curves)
                if best is None or (max(len(c)-1 for c in curves),score)<(best['max_adapter_edges'],best['adapter_edges']):
                    best=dict(context=ctx,incoming=s,words=words,centre=centre,outgoing=outgoing,adapter_edges=score,max_adapter_edges=max(len(c)-1 for c in curves),curves=curves)
            records.append(best if best is not None else dict(context=ctx,incoming=s,failure=True))
    print('palettes',a,b,'records',len(records),'failures',sum('failure' in r for r in records),flush=True)

print('maximum edges',max(r.get('adapter_edges',0) for r in records),flush=True)
print('max single curve columns',max(len(c) for r in records if 'curves' in r for c in r['curves']),flush=True)
assert len(records)==234 and all('failure' not in r for r in records)
records.sort(key=lambda r:(r['context'],r['incoming']))
starts=[0,1,3,5,8,11]
for row,r in enumerate(records):
    phase=digit(8,scalar['phaseWord'],3*r['context'])
    assert row==digit(256,scalar['offsetWord'],r['context'])+r['incoming']-starts[phase]
columns=sorted({tuple(c) for r in records for curve in r['curves'] for c in curve[1:-1]})
column_ids={c:i for i,c in enumerate(columns)}
curves=sorted({tuple(column_ids[tuple(c)] for c in curve[1:-1]) for r in records
               for curve in r['curves']},key=lambda c:(len(c),c))
curve_ids={c:i for i,c in enumerate(curves)}
assert len(columns)<256 and len(curves)<256
blobs={
    'scripts':''.join(''.join(str(a) for a in word+[3]*(3-len(word))) for r in records for word in r['words']),
    'outputs':''.join(chr(65+s) for r in records for s in r['outgoing']),
    'columns':''.join(''.join(map(str,c)) for c in columns),
    'curveColumns':''.join(''.join(f'{a:02X}' for a in list(c)+[0]*(5-len(c))) for c in curves),
    'lengths':''.join(str(0 if not c else len(c)+1) for c in curves),
    'selectors':''.join(f'{curve_ids[tuple(column_ids[tuple(c)] for c in curve[1:-1])]:02X}'
                        for r in records for curve in r['curves'])}
assert len(blobs['scripts'])==9*234 and len(blobs['outputs'])==2*234
header='''import MettapediaFourColor.JunctionStripPatterns

/-!
# Short controls for the common palette junction construction

Each row stores three spare-colour words and two jointly selected output
states. Strip adapters share a pool of seven-vertex columns. No complete
junction colouring is stored. Every control and interface is checked by
the palette-junction theorems.
-/
namespace FourColor.PaletteJunctionControls
open TriangularColourFlux JunctionStripPatterns
abbrev Row := Fin 234
'''
word_values={
    'scripts':[int(a) for a in blobs['scripts']],
    'outputs':[ord(a)-65 for a in blobs['outputs']],
    'columns':[int(a) for a in blobs['columns']],
    'curveColumns':[a for c in curves for a in list(c)+[0]*(5-len(c))],
    'lengths':[0 if not c else len(c)+1 for c in curves],
    'selectors':[curve_ids[tuple(column_ids[tuple(c)] for c in curve[1:-1])]
                 for r in records for curve in r['curves']]}
bases={'scripts':4,'outputs':16,'columns':4,'curveColumns':128,'lengths':8,'selectors':128}
def pack(values,base):
    word=0
    for value in reversed(values):
        assert 0<=value<base
        word=base*word+value
    return word
body='\n'.join(f'set_option linter.style.longLine false in\ndef {name} : ℕ := {pack(values,bases[name])}\n' for name,values in word_values.items())
footer="""
def digit (base word i : ℕ) : ℕ := word/base^i%base

def script (r : Row) (i k : Fin 3) : Colour :=
  ⟨digit 4 scripts (9*r.val+3*i.val+k.val),Nat.mod_lt _ (by decide)⟩

def output (r : Row) (i : Fin 2) : State :=
  ⟨digit 16 outputs (2*r.val+i.val)%13,Nat.mod_lt _ (by decide)⟩

def curve (r : Row) (p : Fin 3) : ℕ := digit 128 selectors (3*r.val+p.val)

def steps (r : Row) (p : Fin 3) : ℕ := digit 8 lengths (curve r p)%7

def middle (r : Row) (p : Fin 3) (x : ℕ) (y : Fin 7) : Colour :=
  let column := digit 128 curveColumns (5*curve r p+x)
  ⟨digit 4 columns (7*column+y.val),Nat.mod_lt _ (by decide)⟩

end FourColor.PaletteJunctionControls
"""
text=header+body+footer
args.output.write_text(text)
summary=dict(status='exact joint control discovery passed',rows=len(records),
             column_pool=len(columns),curve_pool=len(curves),
             control_bytes=sum((bases[name].bit_length()-1)*len(values) for name,values in word_values.items())//8+1,source_bytes=len(text.encode()),
             source_sha256=hashlib.sha256(text.encode()).hexdigest(),
             maximum_adapter_steps=max(len(c)-1 for r in records for c in r['curves']),
             old_complete_fields_used=0,whole_fields_stored=0,
             scope='Finite discovery; Lean proves the common construction and checks the exact controls. Universal spherical core supply remains open.')
if args.receipt:args.receipt.write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
