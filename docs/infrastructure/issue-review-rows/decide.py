#!/usr/bin/env python3
"""Record one decision about one issue and edit its file. See BRIEF.md."""
import sys,re,os,json,argparse,subprocess,fcntl
R=os.environ.get('DR','/home/user/heather'); S=os.environ.get('DS',os.path.dirname(os.path.abspath(__file__))); D='2026-12-23'
G=json.load(open(S+'/groups.json')); OWN={s:g for g,l in G.items() for s in l}
def P(s): return f'{R}/issues/{s}.md'
def split(t):
    m=re.match(r'---\n(.*?)\n---\n?(.*)',t,re.S); return m.group(1),m.group(2)
def field(fm,k,v=None):
    m=re.search(rf'^{k}:[ \t]*(.*)$',fm,re.M)
    if v is None: return m.group(1).split('#')[0].strip() if m else ''
    return re.sub(rf'^{k}:.*$',lambda _:f'{k}: {v}',fm,count=1,flags=re.M) if m else fm+f'\n{k}: {v}'
def lab(fm,add=(),drop=()):
    l=[x.strip() for x in field(fm,'labels').strip('[]').split(',') if x.strip()]
    l=[x for x in l if x not in drop]+[x for x in add if x not in l]
    return field(fm,'labels','['+', '.join(l)+']')
def save(s,fm,b): open(P(s),'w').write(f'---\n{fm}\n---\n{b if b.startswith(chr(10)) else chr(10)+b}'.rstrip('\n')+'\n')
def log(b,e):
    e='- '+D+': '+e.strip().replace('\n','\n  ')
    b=b.rstrip('\n')
    if '\n## Log' not in b: b+='\n\n## Log'
    return b+('\n\n' if b.endswith('## Log') else '\n')+e+'\n'
def die(m): sys.exit('error: '+m)
a=argparse.ArgumentParser(description=__doc__); sub=a.add_subparsers(dest='c',required=True)
def cmd(n,h):
    p=sub.add_parser(n,help=h); p.add_argument('slug'); return p
p=cmd('done','close: done'); p.add_argument('reason'); p.add_argument('--evidence',required=True)
p=cmd('obsolete',"close: can't come up any more"); p.add_argument('reason'); p.add_argument('--evidence',required=True)
p=cmd('merge','close: another issue covers it'); p.add_argument('target'); p.add_argument('reason'); p.add_argument('--keep-text',default='',help='what only this issue said; goes into the target')
p=cmd('rewrite','the file has a new text'); p.add_argument('reason'); p.add_argument('--body-file'); p.add_argument('--title')
p=cmd('keep','leave the text'); p.add_argument('reason')
p=cmd('new','file a new issue'); p.add_argument('--title',required=True); p.add_argument('--area',required=True); p.add_argument('--labels',default=''); p.add_argument('--milestone',default=''); p.add_argument('--body-file',required=True); p.add_argument('--group',required=True); p.add_argument('--reason',default='')
for n in('rewrite','keep','new','merge','done','obsolete'):
    q=sub.choices[n]; q.add_argument('--lost',action='store_true',help='the old toolchain or library could do this and today\'s can\'t')
    q.add_argument('--minus',action='store_true',help='needs a decision by Minus')
    if n in('rewrite','keep'): q.add_argument('--milestone',default=None); q.add_argument('--labels-add',default='')
st=sub.add_parser('status',help='what is left in a group'); st.add_argument('group')
x=a.parse_args()
if getattr(x,'milestone',None): x.milestone=x.milestone.strip().strip('[]')
def rows(g):
    f=f'{S}/out/{g}.jsonl'; o={}
    if os.path.exists(f):
        for l in open(f):
            r=json.loads(l); o[r['slug']]=r
    return o
if x.c=='status':
    r=rows(x.group); left=[s for s in G[x.group] if s not in r]
    import collections; print(dict(collections.Counter(v['decision'] for v in r.values()))); print(len(left),'left:',' '.join(left)); sys.exit()
g=x.group if x.c=='new' else OWN.get(x.slug) or die(f'{x.slug} is not in the list of open issues')
row={'slug':x.slug,'group':g,'decision':x.c,'reason':getattr(x,'reason',''),'lost':x.lost,'minus':x.minus}
if x.c=='new':
    if os.path.exists(P(x.slug)): die('exists already')
    fm=f'title: {json.dumps(x.title,ensure_ascii=False) if re.search("[:`#\\[\\]]",x.title) else x.title}\nstatus: open\nlabels: [{x.labels}]\narea: {x.area}'
    if x.milestone: fm+=f'\nmilestone: [{x.milestone}]'
    fm+=f'\ncreated: {D}\nupdated: {D}'
    b=open(x.body_file).read()
    if len(b.strip())<80: die('body too short')
else:
    fm,b=split(open(P(x.slug)).read())
    fm=field(fm,'updated',D)
    if x.c in('done','obsolete'):
        if x.c=='done':
            c=[p for p in re.findall(r'(?:lib|crates|docs|scripts|editors|perf|book|web|lean|examples|issues|work)/[\w./+-]*[\w]',x.evidence) if not os.path.exists(R+'/'+p)]
            if c: die(f'evidence names files that are not here: {c}')
        fm=field(fm,'status','closed')
        b=log(b,('Closed: done. ' if x.c=='done' else "Closed: this can't come up any more. ")+x.reason.strip()+('' if x.reason.strip().endswith('.') else '.')+' '+x.evidence)
        row['evidence']=x.evidence
    elif x.c=='merge':
        if not os.path.exists(P(x.target)) or x.target==x.slug: die('no such target')
        tf,tb=split(open(P(x.target)).read())
        if field(tf,'status')=='closed': die('the target is closed')
        fm=field(fm,'status','closed'); b=log(b,f'Closed: merged into [[{x.target}]]. {x.reason}')
        row['target']=x.target; row['keep_text']=x.keep_text
        if x.keep_text.strip():
            if OWN.get(x.target,g)==g:
                with open(P(x.target),'r+') as f:
                    fcntl.flock(f,fcntl.LOCK_EX); tf,tb=split(open(P(x.target)).read())
                    h='## From merged issues'
                    e=f'- [[{x.slug}]]: '+x.keep_text.strip().replace('\n','\n  ')
                    if h in tb:
                        i=tb.index(h); j=tb.find('\n## ',i+5); j=len(tb) if j<0 else j
                        tb=tb[:j].rstrip('\n')+'\n'+e+'\n'+tb[j:]
                    else:
                        j=tb.find('\n## Log'); j=len(tb) if j<0 else j
                        tb=tb[:j].rstrip('\n')+f'\n\n{h}\n\n{e}\n'+tb[j:]
                    save(x.target,tf,tb)
            else: row['deferred']=True; print('the target belongs to another group; the text will be added at the end')
    elif x.c=='rewrite':
        if x.body_file:
            n=open(x.body_file).read()
            i=b.find('## From merged issues')
            if i>=0 and '## From merged issues' not in n:
                j=b.find('\n## ',i+5); n=n.rstrip('\n')+'\n\n'+b[i:(len(b) if j<0 else j)].rstrip('\n')+'\n'
            b=n
        if x.title: fm=field(fm,'title',json.dumps(x.title,ensure_ascii=False) if re.search(r'[:`#\[\]]',x.title) else x.title)
        old=subprocess.run(['git','-C',R,'cat-file','-e',f'legacy-final-2026-12:issues/{x.slug}.md'],capture_output=True).returncode==0
        ptr=f'git show legacy-final-2026-12:issues/{x.slug}.md'
        if old and ptr not in b:
            i=b.find('\n## Log'); i=len(b) if i<0 else i
            b=b[:i].rstrip('\n')+f'\n\nThe text before the move to K1: `{ptr}`.\n'+b[i:]
    if x.c in('rewrite','keep'):
        if x.milestone is not None: fm=field(fm,'milestone',f'[{x.milestone}]')
        if x.labels_add: fm=lab(fm,[l.strip() for l in x.labels_add.split(',')])
        if x.c=='keep' and not (x.lost or x.minus or x.milestone or x.labels_add): fm=split(open(P(x.slug)).read())[0]
if x.c in('new','rewrite','keep'):
    if x.lost: fm=lab(fm,['lost-in-cutover'])
    if x.minus: fm=lab(fm,['ask-minus'])
ls=[l for l in re.findall(r'\[\[([^\]]+)\]\]',b) if not os.path.exists(P(l))]
if x.c!='keep' and ls: die(f'links that do not resolve: {ls}')
save(x.slug,fm,b)
with open(f'{S}/out/{g}.jsonl','a') as f: f.write(json.dumps(row,ensure_ascii=False)+'\n')
print('ok',x.c,x.slug)
