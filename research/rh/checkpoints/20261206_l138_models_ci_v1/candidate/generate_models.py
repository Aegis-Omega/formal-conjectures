#!/usr/bin/env python3
"""Generate proof-carrying fixed-point cache blocks; no native_decide or trusted Python theorem."""
import argparse, hashlib, json, re, shutil, tempfile
from pathlib import Path
from functools import lru_cache

ROOT = Path(__file__).resolve().parent
PIN = '140181ebc48fa66fd12911cee10fa95622a0f12a'
P = 224
S = 1 << P
Z = (0, 0)
B = range(-360, 361)
F = tuple(range(-1500, -360)) + tuple(range(361, 1501))
MODES = tuple(n for n in B if n not in (0, 1))
PI = (84697170390693080676774248196214871167529695045294340224650723654296,
      84697170390693080676774248196214871167529695045294340224650723654297)
EXPECTED = {
 'near': (1195686513257445171188423832334092504770834366008468206420959128992727,1195686513257445171188423832334092504770834366008468206420959150051998),
 'far': (4968605421619705032511949943111037653136641396524701161828150017261152,4968605421619705032511949943111037653136641396524701161828150018019140),
}
DENOM = [(431612233492267299280543340844697089997455156469492716376933800292836,431612233492267299280543340844697089997455156469492716376933800293556),(387618332029388037988581720520369086835872213453895479647330811194,387618332029388037988581720520369086835872213453895479647330812002)]
PINS = {
 'lean/generated/CvSL138FastBoxDataV1.lean.src':'58e38abaab753abefe03a2e2d8797bbaf1e91ec3',
 'lean/CvSL138FixedPointV1.lean.src':'01be4ceb6d42d2835350a23fb68ee84c4bee4e93',
 'lean/CvSL138CentreScalarsV1.lean.src':'2767fbbfb0af49816b8a61b3b33f34960bd33092',
 'lean/CvSL138CentreEvalV1.lean.src':'7ea69347ce257216f45a89ad5d03cdffec37bf6c',
 'allowance/CvSL138AllowanceNumeralsV1.lean.src':'4b1e2387b1b8ecac64c6aa4f9dc0cb4a8419808a',
 'allowance/CvSL138AllowancePartsV1.lean.src':'463700a3f391f34375ab496c35e71da663ba1c34',
 'allowance/CvSL138AllowanceNearClosedV1.lean.src':'cc330de6a4d4c5d5fd40963c1b42643a571ae13c',
 'allowance/CvSL138AllowanceNearDenomV1.lean.src':'173c792b3d9702830d5596c1e7d4bd1b74ad111a',
 'allowance/CvSL138AllowanceBlocksV1.lean.src':'b8a97554d84ec2a6cd5edfa2d8937c75422df0f9',
 'hb/CvSL138CentreReflectionV1.lean.src':'0dc67243e0db5a9fa8b819a04540682453aa581f',
}
FAMILIES = {'near0':'nearNumerIv false','near1':'nearNumerIv true','moment0':'momentIv 0','moment1':'momentIv 1','moment2':'momentIv 2','farDiag':'farDiagIv'}

def need(ok,msg):
    if not ok: raise ValueError(msg)

def cd(a,b):
    need(b>0,'nonpositive denominator'); return -((-a)//b)
def rat(a,b):
    need(b>0,'nonpositive denominator'); return (a*S//b,cd(a*S,b))
def exact(a): return (a*S,a*S)
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def neg(a): return (-a[1],-a[0])
def sub(a,b): return add(a,neg(b))
def mul(a,b):
    p=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]); return (min(p)//S,cd(max(p),S))
def square(a):
    lo,hi=mul(a,a); return (max(0,lo),hi)
def inv(a):
    need(0<a[0]<=a[1],'bad positive interval'); return (S*S//a[1],cd(S*S,a[0]))
def div(a,b): return mul(a,inv(b) if b[0]>0 else neg(inv(neg(b))))
def isum(xs):
    lo=hi=0
    for l,h in xs: lo+=l; hi+=h
    return (lo,hi)

def gitblob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def parse_boxes(src):
    def chunk(name,end,size,padded):
        part=src.split('private def '+name,1)[1].split('private theorem '+end,1)[0]
        out=[(int(a),int(b)) for a,b in re.findall(r'\((-?\d+),\s*(-?\d+)\)',part)]
        need(len(out)==padded and all(a<=b for a,b in out),'bad box data '+name)
        need(all(x==Z for x in out[size:]),'bad padding '+name)
        return out[:size]
    return chunk('tauChunks','tauLengths',1501,1504),chunk('diagChunks','diagLengths',361,384)

def read_pinned(checkpoint):
    base=checkpoint/'codex_l138'
    raw={}
    for path,sha in PINS.items():
        content=(base/path).read_bytes(); need(gitblob(content)==sha, 'blob mismatch: '+path); raw[path]=content.decode()
    values=raw['allowance/CvSL138AllowanceNumeralsV1.lean.src']
    for key,expected in EXPECTED.items():
        m=re.search(key+r'ModelSquares := ⟨(-?\d+),\s*(-?\d+)⟩',values)
        need(m is not None and tuple(map(int,m.groups()))==expected,'target mismatch '+key)
    return parse_boxes(raw['lean/generated/CvSL138FastBoxDataV1.lean.src'])

def calculate(tau,diag):
    L=rat(13,8); twoPi=mul(exact(2),PI); off=div(L,mul(exact(2),square(PI)))
    freq=div(twoPi,L); rateSq=square(div(L,PI))
    @lru_cache(None)
    def num(n): return (-1 if n<0 else 1)*sum(tau[abs(n)])
    @lru_cache(None)
    def t(n): return rat(num(n),1<<49)
    @lru_cache(None)
    def ii(n): return rat(-1 if n<0 else 1,abs(n))
    @lru_cache(None)
    def denominator(n): return add(square(mul(freq,exact(n))),rat(1,4))
    @lru_cache(None)
    def w(n): return inv(denominator(n))
    def entry(n,m): return rat(sum(diag[abs(n)]),1<<49) if n==m else mul(off,mul(sub(t(n),t(m)),ii(n-m)))
    cs=[[mul(exact(n),w(n)) if b else w(n) for n in B] for b in (0,1)]
    den=[isum(square(c) for c in row) for row in cs]
    def near_raw(b,n): return isum(mul(cs[b][m+360],mul(twoPi,entry(m,n))) for m in B)
    def ratio(a,d,bits): return rat(-a if d<0 else a,abs(d)*(1<<bits))
    powdata=[[num(m)**p for m in F] for p in (0,1,2)]
    def moment(p,n): return isum(ratio(a,m-n,49*p) for a,m in zip(powdata[p],F))
    def fd(n): return isum(ratio((num(m)-num(n))**2,(m-n)**2,98) for m in F)
    fs={'near0':lambda n:near_raw(0,n),'near1':lambda n:near_raw(1,n),'moment0':lambda n:moment(0,n),'moment1':lambda n:moment(1,n),'moment2':lambda n:moment(2,n),'farDiag':fd}
    data={name:[fn(n) for n in range(-360,1)] for name,fn in fs.items()}
    odd={'near1','moment0','moment2'}
    def cache(k,n):
        x=data[k][360-abs(n)]; return neg(x) if n>0 and k in odd else x
    # Independent direct check of reflection at representative positive and zero modes.
    for k,fn in fs.items():
        for n in (0,1,173,360): need(cache(k,n)==fn(n),'reflection mismatch '+k+':'+str(n))
    @lru_cache(None)
    def col0(n): return mul(mul(exact(n-1),w(n)),denominator(0))
    @lru_cache(None)
    def col1(n): return mul(neg(mul(exact(n),w(n))),denominator(1))
    def apply(f,n): return add(add(mul(f(0),col0(n)),mul(f(1),col1(n))),f(n))
    def far(n,j):
        if n==j: base=cache('farDiag',n)
        else:
            d=lambda p:sub(cache('moment'+str(p),n),cache('moment'+str(p),j))
            base=mul(add(sub(d(2),mul(add(t(n),t(j)),d(1))),mul(mul(t(n),t(j)),d(0))),ii(n-j))
        return mul(rateSq,base)
    nearrows=[]; farrows=[]
    for n in MODES:
        u=[apply(lambda m:cache('near'+str(b),m),n) for b in (0,1)]
        nearrows.append(isum(div(mul(a,a),den[b]) for b,a in enumerate(u)))
        farrows.append(apply(lambda m:apply(lambda j:far(m,j),n),n))
    return data,den,{'near':nearrows,'far':farrows}

def lit(iv): return f'⟨{iv[0]}, {iv[1]}⟩'
def sizes(n,block): return [min(block,n-k) for k in range(0,n,block)]
def lelist(xs): return '['+', '.join(map(str,xs))+']'
def emit(out,data,rows,cacheblock,rowblock):
    out.mkdir(parents=True,exist_ok=False)
    order=[]
    def write(name,body):
        (out/(name+'.lean')).write_text(body,encoding='utf-8'); order.append(name)
    def imp(*names): return ''.join('import '+n+'\n' for n in names)
    opts='set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
    common='open AEGIS.CvSL138FixedPointV1 AEGIS.CvSL138CentreEvalV1\nopen AEGIS.CvSL138ModelCacheV1 AEGIS.CvSL138AllowanceRangeV1\n'
    cacheNS='AEGIS.CvSL138ModelCacheChecksV1'
    core='CvSL138ModelCacheV1'; dname='CvSL138ModelCacheDataV1'; checks='CvSL138ModelCacheChecksV1'; rname='CvSL138ModelRowsV1'
    write(core,(ROOT/(core+'.lean.src')).read_text())
    s=imp(core)+'\nnamespace AEGIS.CvSL138ModelCacheDataV1\nopen AEGIS.CvSL138FixedPointV1\n'+opts
    for k,arr in data.items():
        need(len(arr)==361,'bad cache length')
        s+=f'\nprivate def {k}Chunks : List (List Iv) := [\n'+',\n'.join('  ['+', '.join(lit(v) for v in arr[i:i+16])+']' for i in range(0,361,16))+ '\n]\n'
        s+=f'def {k}Data (k : Nat) : Iv := (({k}Chunks[k / 16]?.getD [])[k % 16]?).getD ⟨0, 0⟩\n'
    write(dname,s+'\nend AEGIS.CvSL138ModelCacheDataV1\n')
    checkmods=[]; alls=[]
    for k,fn in FAMILIES.items():
        expr=f'(halfCheck {k}Data ({fn}))'; names=[]
        for start in range(0,361,cacheblock):
            count=min(cacheblock,361-start); name=f'{k}_{start}'; mod=f'CvSL138ModelCheck{k[0].upper()+k[1:]}{start:03d}V1'; names.append(name); checkmods.append(mod)
            write(mod,imp(dname)+common+'open AEGIS.CvSL138ModelCacheDataV1\n'+opts+f'namespace {cacheNS}\n\ntheorem {name} : checkRange {expr} {start} {count} = true := by decide +kernel\n\nend {cacheNS}\n')
        ss=lelist(sizes(361,cacheblock))
        alls.append(f'theorem {k}_all : checkRange {expr} 0 361 = true := by\n  rw [← show checkRanges {expr} 0 {ss} = checkRange {expr} 0 361 from checkRanges_eq {expr} 0 {ss}]\n  simp only [checkRanges, Nat.reduceAdd, '+', '.join(names)+', Bool.and_self]\n')
    write(checks,imp(*checkmods)+common+'open AEGIS.CvSL138ModelCacheDataV1\n'+opts+f'namespace {cacheNS}\n\n'+'\n'.join(alls)+f'\nend {cacheNS}\n')
    write(rname,(ROOT/(rname+'.lean.src')).read_text())
    rowmods=[]; proofs=[]; rowns='AEGIS.CvSL138ModelSumsV1'; ropen='open Finset\nopen AEGIS.CvSL138FixedPointV1 AEGIS.CvSL138AllowanceBlocksV1\nopen AEGIS.CvSL138ModelRowsV1\n'
    for k,rs in rows.items():
        names=[]
        for start in range(0,719,rowblock):
            size=min(rowblock,719-start); name=f'{k}_{start}'; names.append(name); mod=f'CvSL138Model{k.title()}Sum{start:03d}V1'; rowmods.append(mod)
            write(mod,imp(rname)+ropen+opts+f'namespace {rowns}\ntheorem {name} : sumBlock (onFin {k}Row) {start} {size} = {lit(isum(rs[start:start+size]))} := by decide +kernel\nend {rowns}\n')
        ss=lelist(sizes(719,rowblock))
        proofs.append(f'theorem {k}_sum_cached : Iv.sum univ {k}Row = values.{k}ModelSquares := by\n  rw [← sumBlocks_all {k}Row {ss} (by decide)]\n  simp only [sumBlocks, Nat.reduceAdd, '+', '.join(names)+']\n  decide +kernel\n')
    final='CvSL138AllowanceModelsClosedV1'
    s=imp(*rowmods)+ropen+'''open AEGIS.CvSL138AllowancePartsV1 AEGIS.CvSL138AllowanceEvalV1
open AEGIS.CvSL138CentreEvalV1
open AEGIS.CvSL138AllowanceNearDenomV1 (denomData_eq)
open AEGIS.CvSL138AllowanceNumeralsV1 (values)
'''+opts+f'namespace {rowns}\n\n'+'\n'.join(proofs)+'''\n/-- Exact original near trace, with the original interval multiplication semantics. -/
theorem nearModelSum_eq : nearModelSum normNearIv nearDenomIv = values.nearModelSquares := by
  simpa only [nearRow, nearCached_eq, denomData_eq, nearModelSum, normNearIv] using near_sum_cached

/-- Exact original far trace; no symmetry assumption on compressed rows. -/
theorem farModelSum_eq : farModelSum farBaseIv = values.farModelSquares := by
  simpa only [farRow, farCached_eq, farModelSum] using far_sum_cached

theorem allowance_ok : checkAllowance = true :=
  AEGIS.CvSL138AllowanceNearClosedV1.allowance_ok_of_models nearModelSum_eq farModelSum_eq

end AEGIS.CvSL138ModelSumsV1

#print axioms AEGIS.CvSL138ModelSumsV1.nearModelSum_eq
#print axioms AEGIS.CvSL138ModelSumsV1.farModelSum_eq
#print axioms AEGIS.CvSL138ModelSumsV1.allowance_ok
'''
    write(final,s)
    (out/'replay-order.txt').write_text('\n'.join(order)+'\n')
    return order

def selftest():
    need(cd(-7,3)==-2 and cd(7,3)==3,'rounding')
    need(rat(-1,3)==neg(rat(1,3)),'negative rational')
    need(mul(neg(rat(2,3)),rat(7,9))==neg(mul(rat(2,3),rat(7,9))),'mul reflection')
    need(mul(neg(rat(2,3)),neg(rat(7,9)))==mul(rat(2,3),rat(7,9)),'mul double reflection')
    need(sizes(719,32)==[32]*22+[15] and sum(sizes(361,4))==361,'coverage')
    # Full-sized synthetic arithmetic run, NOT the repository data.
    tau=[(0,0)]+[(3*n-1,3*n+1) for n in range(1,1501)]
    diag=[(10000+n,10002+n) for n in range(361)]
    data,den,rows=calculate(tau,diag)
    need(den==DENOM,'pinned denominator witness')
    need(all(len(v)==719 for v in rows.values()),'row coverage')
    with tempfile.TemporaryDirectory() as td:
        out=Path(td)/'src'; order=emit(out,data,rows,12,32)
        need(len(order)==len(set(order)) and all((out/(m+'.lean')).is_file() for m in order),'module coverage')
        need(order[-1]=='CvSL138AllowanceModelsClosedV1','final module')
        for path in out.glob('*.lean'):
            need(not re.search(r'\b(sorry|admit|axiom|native_decide)\b',path.read_text()),'forbidden token '+path.name)
        print('PASS synthetic arithmetic, reflection samples, module generation, source token scan; generated modules:',len(order))

def main():
    p=argparse.ArgumentParser();p.add_argument('--checkpoint',type=Path);p.add_argument('--out',type=Path);p.add_argument('--cache-block',type=int,default=4);p.add_argument('--row-block',type=int,default=32);p.add_argument('--self-test',action='store_true');a=p.parse_args()
    if a.self_test: selftest();return
    need(a.checkpoint is not None and a.out is not None,'provide --checkpoint and --out')
    need(1<=a.cache_block<=361 and 1<=a.row_block<=719,'invalid block sizes')
    tau,diag=read_pinned(a.checkpoint)
    data,den,rows=calculate(tau,diag)
    need(den==DENOM,'near denominator mismatch')
    totals={k:isum(rs) for k,rs in rows.items()}; need(totals==EXPECTED,'model aggregate mismatch')
    order=emit(a.out,data,rows,a.cache_block,a.row_block)
    receipt={'base':PIN,'source_blobs':PINS,'denom':den,'totals':totals,'cache_entries':{k:len(v) for k,v in data.items()},'rows':{k:len(v) for k,v in rows.items()},'cache_block':a.cache_block,'row_block':a.row_block,'modules':len(order),'numerical_status':'PASS','lean_kernel_status':'NOT_RUN','CentreIntervals':'OPEN'}
    (a.out/'numerical-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt,indent=2))
if __name__=='__main__': main()
