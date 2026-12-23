# Checks the readers' rows against the tracker. Read-only. Usage: final_check.py
import json,re,os,collections
S='/tmp/claude-0/s/677806841849/scratchpad/'; R='/home/user/heather/issues/'
def fm(s):
    p=R+s+'.md'
    if not os.path.exists(p): return None
    t=open(p).read(); h=t.split('---',2)[1]
    return {m[1]:m[2].strip() for m in re.finditer(r'(?m)^([a-z-]+): ?(.*)$',h)}, t
start=[l.strip().split()[0] for g in 'ABCDEFGHIJ' for l in open(S+f'group-{g}.txt') if l.strip()]
rows={}; 
for g in 'ABCDEFGHIJ':
    p=S+f'out/{g}.jsonl'
    if os.path.exists(p):
        for l in open(p):
            d=json.loads(l); rows[d['slug']]=d
print('start',len(start),'dups',len(start)-len(set(start)),'rows',len(rows))
miss=[s for s in start if s not in rows]; print('missing',len(miss),miss[:5])
print(collections.Counter(d['decision'] for d in rows.values()))
for s,d in rows.items():
    f=fm(s)
    if not f: print('no file',s); continue
    st=f[0].get('status'); want='closed' if d['decision'] in('done','obsolete','merge') else 'open'
    if (st=='closed')!=(want=='closed'): print('status',s,d['decision'],st)
    if d['decision'] in('done','obsolete') and not d.get('evidence'): print('no evidence',s)
    if d.get('lost') and want=='open' and 'lost-in-cutover' not in f[0].get('labels',''): print('no lost label',s)
    if d['decision']=='merge':
        t=d['target']; seen=[]
        while t in rows and rows[t]['decision']=='merge' and t not in seen: seen.append(t); t=rows[t]['target']
        ft=fm(t)
        if not ft or ft[0].get('status')=='closed': print('merge into closed/missing',s,'->',t)
        if d.get('deferred'): print('deferred',s,'->',t,'| text' if d.get('keep_text') else '| no text')
        elif ft and s not in ft[1]: print('target does not name it',s,'->',t)
