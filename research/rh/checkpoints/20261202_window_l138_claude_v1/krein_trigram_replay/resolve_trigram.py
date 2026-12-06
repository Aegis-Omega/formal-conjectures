"""Workflow rh-trigram-exact-head-v1.yml stage-1 resolver (git ls-files of the pin checkout + generated fifteenth-cell module)."""
import pathlib, re, subprocess, sys, json
root=pathlib.Path(sys.argv[1]); out=sys.argv[2]
ho=lambda p: subprocess.check_output(['git','hash-object',str(p)],text=True).strip()
skip=('.baseline','.li-provider','.lake','.git')
tracked=[pathlib.Path(x) for x in subprocess.check_output(['git','-C',str(root),'ls-files','--','*.lean'],text=True).splitlines()]
if (root/'research/rh/m8_kernel_v1/RHKreinFifteenthCellDirectCorrectionV1.lean').is_file(): tracked.append(pathlib.Path('research/rh/m8_kernel_v1/RHKreinFifteenthCellDirectCorrectionV1.lean'))
tracked=[p for p in tracked if (root/p).is_file()]
generated=pathlib.Path('research/rh/m8_kernel_v1/RHKreinFifteenthCellDirectCorrectionV1.lean')
sources={str(p):p for p in tracked}
by_stem={}
for p in sources.values(): by_stem.setdefault(p.stem,[]).append(p)
order=[];visiting=set();visited=set()
def resolve(name):
    if name in ('AEGISOverlay.RHKreinCorrectionSymbolV1','RHKreinExplicitCorrectionV1'):
        p=pathlib.Path('research/rh/m8_kernel_v1/CorrectionSymbolAdapter.lean')
        if ho(root/p)!='cb70597230e1cd1863bef40e0901c9e317dedf20': raise ValueError('PR53_CORRECTION_ADAPTER_DRIFT')
        return p
    hop={'WeilThreeBlockPrimeEvaluationV30':'1aa66fb90ef94aabdbb228c71fe95610c95ba1b7','WeilThreeBlockNormBridgeV21':'96cc55e2402da367483f751ac382521622f0eeb1',
         'WeilThreeBlockRationalV1':'7baba140b1cd6d44177b17000fbb93167edec3ba','WeilThreeBlockTranslatedPacketsV22':'85d3ff56e185b306a370d0e30c0b991afd1d5b6b'}
    if name in hop:
        p=pathlib.Path('research/rh/aegis_source_4d7578e/lean')/(name+'.lean.src')
        if ho(root/p)!=hop[name]: raise ValueError('HEADER_ONLY_PORT_SOURCE_DRIFT '+name)
        return p
    cand=name.replace('.','/')+'.lean'
    if cand in sources: return sources[cand]
    if name.split('.')[0] in {'Mathlib','Batteries','Aesop','Qq','Plausible','Lean','Init','Std','ImportGraph','ProofWidgets','LeanSearchClient','Lc','Hadamard','FunctionsOfOneComplexVariable'}: return None
    m=by_stem.get(name.split('.')[-1],[])
    if len(m)>1:
        if len({ho(root/p) for p in m})!=1: raise ValueError(f'DIVERGENT_DUPLICATE_IMPORT {name}: {m}')
        return sorted(m,key=lambda p:(len(str(p)),str(p)))[0]
    if not m:
        a=pathlib.Path('research/rh/aegis_source_4d7578e/lean')/(name.split('.')[-1]+'.lean.src')
        if (root/a).is_file(): return a
    if len(m)!=1: raise ValueError(f'IMPORT_NOT_UNIQUE {name}: {m}')
    return m[0]
def visit(name):
    if name in visited: return
    if name in visiting: raise ValueError('IMPORT_CYCLE '+name)
    p=resolve(name)
    if p is None: return
    visiting.add(name)
    for d in re.findall(r'^import\s+([\w.]+)',(root/p).read_text(),re.M): visit(d)
    visiting.remove(name); visited.add(name); order.append((name,p))
visit('RHKreinTrigramAdaptiveV1')
open(out,'w').write(''.join(f'{n}\t{p}\t{ho(root/p)}\n' for n,p in order))
print('ROOT_SOURCE_CLOSURE_COUNT=%d'%len(order), 'last=',order[-1][0])
