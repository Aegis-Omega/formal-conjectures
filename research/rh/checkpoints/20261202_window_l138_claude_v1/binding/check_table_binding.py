"""Check that the Lean data of CvSTauFinalL138V1 (tau, k=1..1500) and CvSDiagL138DataV1 (diagonal, n=0..360)
equal the final table boxes_l138.json numerator for numerator. usage: python3 -I check_table_binding.py TABLE MODULES_DIR"""
import sys,json,hashlib
tab,mods=sys.argv[1:]
print('table sha256',hashlib.sha256(open(tab,'rb').read()).hexdigest())
F=json.load(open(tab)); assert F['scale_power2']==48
O=2**56
def lst(path,name):
    s=open(path).read(); a=s.index('def %s : List ℕ := ['%name); b=s.index(']',a)
    return [int(x)-O for x in s[a:b].split('[',1)[1].split(',')]
ft=[tuple(x) for x in F['tau']]; assert ft[0]==(0,0) and len(ft)==1501
t=mods+'/CvSTauFinalL138V1.lean'; d=mods+'/CvSDiagL138DataV1.lean'
ok_t=list(zip(lst(t,'v2LoN'),lst(t,'v2HiN')))==ft[1:]
ok_d=list(zip(lst(d,'dLoN'),lst(d,'dHiN')))==[tuple(x) for x in F['diagonal']]
print('tau k=1..1500 equal:',ok_t,' diagonal n=0..360 equal:',ok_d)
sys.exit(0 if ok_t and ok_d else 1)
