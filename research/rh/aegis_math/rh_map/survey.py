import os,re,sys,collections,json
root=sys.argv[1]
def top(p):
    parts=p.split('/')
    if parts[0]=='research': return '/'.join(parts[:3]) if len(parts)>3 else '/'.join(parts[:2])+'/(top)'
    return '/'.join(parts[:2]) if len(parts)>2 else parts[0]+'/(top)'
G=collections.defaultdict(lambda: collections.Counter()); thms=collections.defaultdict(list); imps=collections.defaultdict(collections.Counter)
for base in ('research/rh','AegisRH'):
    for d,_,fs in os.walk(base):
        for f in fs:
            p=os.path.join(d,f); k=top(p); g=G[k]
            if not f.endswith('.lean'):
                g['other']+=1; continue
            t=open(p,encoding='utf-8',errors='replace').read()
            g['lean']+=1; g['lines']+=t.count('\n')
            body=re.sub(r'/-.*?-/','',t,flags=re.S); body=re.sub(r'--[^\n]*','',body)
            g['sorry']+=len(re.findall(r'(?<![\w.])(sorry|admit)(?![\w])',body))
            g['axiom']+=len(re.findall(r'^\s*(private\s+)?axiom\s',body,re.M))
            g['native']+=len(re.findall(r'native_decide|ofReduceBool',body))
            g['thm']+=len(re.findall(r'^\s*(private\s+|protected\s+)?(theorem|lemma)\s',body,re.M))
            if re.search(r'Alp(ö|o)ge|grh-lean',t): g['alpoge_hdr']+=1
            if re.search(r'RiemannHypothesis',body): g['mentions_RH']+=1
            for i in re.findall(r'^(?:public\s+)?import\s+(\S+)',t,re.M):
                imps[k][i.split('.')[0] if not i.startswith('FormalConjecturesUtil.AegisQ20') else ('AegisQ20.'+('grh' if re.match(r'FormalConjecturesUtil\.AegisQ20\.(Lib|New)\.',i) else 'own'))]+=1
            for m in re.finditer(r'^\s*theorem\s+(\S*(?:riemann|Riemann|RH|rh_|critical|zero_free|zeroFree)\S*)',body,re.M):
                thms[k].append(m.group(1))
out=[]
for k in sorted(G):
    g=G[k]; out.append(dict(dir=k,**g,imports=dict(imps[k].most_common(6)),rh_thms=sorted(set(thms[k]))[:12]))
json.dump(out,open(sys.argv[2],'w'),indent=1,ensure_ascii=False)
for o in out:
    print(f"{o['dir'][:44]:44} lean={o.get('lean',0):4} lines={o.get('lines',0):7} thm={o.get('thm',0):5} sorry={o.get('sorry',0):3} ax={o.get('axiom',0):3} nat={o.get('native',0):3} alp={o.get('alpoge_hdr',0):3} RH={o.get('mentions_RH',0):3} other={o.get('other',0):5} imp={o['imports']}")
