import random,sys
seed,N=int(sys.argv[1]),int(sys.argv[2]); R=random.Random(seed)
Z=[0]; cnt=[0]
def noisy(): return R.random()<Z[0]
# state of vars: o owned, d deferred, x dead/closed, p plain
def dis(v,l):
    l[v]='x'; return [R.choice(['eat(%s)','rel(%s)','func() { eat(%s) }()','go eat(%s)'])%v]
def close(l,vs):
    o=[]
    for v in vs:
        if l[v]=='o' and not noisy(): o+=dis(v,l)
    return o
def ind(b): return ['\t'+x for x in b]
def block(d,loop,n,l,sc):
    out=[];s2=list(sc);t=False
    for _ in range(n):
        b,t=stmt(d,loop,l,s2); out+=b
        if t:break
    inner=[v for v in s2 if v not in sc]
    if not t: out+=close(l,inner)
    for v in inner:l.pop(v,None)
    return out,t
def merge(l,P,sc):
    A=[p for p in P if not p[2]]
    if not A:return True
    for v in sc:
        st={p[1][v] for p in A}
        if len(st)>1:
            for p in A:
                if p[1][v]=='o' and not noisy():p[0].extend(dis(v,p[1]))
            st={p[1][v] for p in A}
        l[v]=st.pop() if len(st)==1 else 'o' if 'o' in st else 'D'
    return False
def stmt(d,loop,l,sc):
    r=R.random(); own=[v for v in sc if l[v]=='o']; free=[v for v in sc if l[v] in 'px']
    if d>0 and r<.3:
        k=R.random()
        if k<.5:
            c=R.choice(['b()','b() && b()','!b() || b()','c1','!c1','c2']); a,e=dict(l),dict(l)
            x,t1=block(d-1,loop,R.randint(1,3),a,sc); y,t2=block(d-1,loop,R.randint(1,3),e,sc) if R.random()<.6 else ([],False)
            t=merge(l,[(x,a,t1),(y,e,t2)],sc)
            return ['if '+c+' {']+ind(x)+['} else {']+ind(y)+['}'],t
        if k<.62 and free: # correlated
            v=R.choice(free); c=R.choice(['c1','c2']); l[v]='D'
            mid,t=block(d-1,loop,1,dict(l),sc)
            return [f'if {c} {{',f'\t{v} = mk()','}']+(mid if not t else [])+[f'if {c if not noisy() else "!"+c} {{',f'\t{R.choice(["eat","rel"])}({v})','}'],False
        if k<.8:
            a=dict(l);x,t=block(d-1,True,R.randint(1,3),a,sc)
            for v in sc:
                if t:break
                if a[v]=='o' and l[v]!='o' and not noisy():x+=dis(v,a)
                if a[v]!='o' and l[v]=='o' and not noisy():x.append(f'{v} = mk()');a[v]='o'
                if a[v]!=l[v]:l[v]='D' if l[v]!='o' else 'o'
            return [R.choice(['for b() {','for range 2 {'])]+ind(x)+['}'],False
        P=[];L=[]
        for h in ['case 0:','case 1:','default:']:
            a=dict(l);x,t=block(d-1,loop,R.randint(1,2),a,sc);P.append((x,a,t));L.append((h,x))
        t=merge(l,P,sc);o=['switch n() {']
        for h,x in L:o+=[h]+ind(x)
        return o+['}'],t
    r=R.random();v=R.choice(sc)
    if noisy():
        return [R.choice([f'eat({v})',f'rel({v})',f'defer rel({v})','risky()',f'use({v})',f'{v} = mk()','return',f'ack({v})',f'{v} = {R.choice(["x","y"])}',f'func() {{ eat({v}) }}()'])],False
    if r<.2:
        if free:v=R.choice(free);l[v]='o';return [f'{v} = mk()'],False
    elif r<.27:
        cnt[0]+=1;u=f'l{cnt[0]}';sc.append(u);l[u]='o';return [f'{u} := mk()',f'_ = {u}'],False
    elif r<.38:
        if own:return dis(R.choice(own),l),False
    elif r<.5:
        if own:
            v=R.choice(own);l[v]='d';k=R.random()
            if k<.5:return [f'defer rel({v})'],False
            if k<.7:l[v]='D';return [f'defer eat({v})'],False
            return ['defer func() {',f'\trel({v})','}()'],False
    elif r<.6:
        if own and free:
            v,w=R.choice(own),R.choice(free);l[w]='o';l[v]='x';return [f'{w} = {v}'],False
    elif r<.66:
        a=[v for v in sc if l[v] in 'opx']
        if len(a)>1:
            v,w=R.sample(a,2);l[v],l[w]=l[w],l[v];return [f'{v}, {w} = {w}, {v}'],False
    elif r<.71:
        a=[v for v in sc if l[v] in 'od']
        if a:return [f'use({R.choice(a)})'],False
    elif r<.77:
        if not own or noisy():return ['risky()'],False
    elif r<.81:return ['if q, e := mke(); e == nil {','\t_ = q','\t'+R.choice(['eat(q)','rel(q)','defer rel(q)']),'}'],False
    elif r<.86:
        if noisy():return [f'syn({v})',f'ack({v})'],False
        return R.choice([[f'if syn({v}) {{',f'\tack({v})','}'],[f's{v} := syn({v})' if False else f'if ok := syn({v}); ok {{',f'\t{R.choice(["ack("+v+")","ack("+R.choice(sc)+")" if noisy() else "ack("+v+")"])}','}'],[f'if !syn({v}) {{']+ind(close(dict(l),sc))+['\treturn','}',f'ack({v})']]),False
    elif r<.91:
        a=dict(l);return ['if b() {']+ind(close(a,sc))+['\treturn','}'],False
    elif r<.94 and loop:return ['if b() {','\t'+R.choice(['break','continue']),'}'],False
    elif not own and r<.96:return ['if b() {','\tpanic(1)','}'],False
    elif not own:return ['func() {','\tdefer func() { recover() }()','\trisky()','}()'],False
    return [f'_ = {v}'],False
L=['package gen','']
for i in range(N):
    Z[0]=R.choice([0,0,.04,.1]); l=dict(x='p',y='p',z='p');sc=['x','y','z']
    b,t=block(R.randint(0,3),False,R.randint(3,9),l,sc)
    if not t:b+=close(l,sc)
    L+=[f'func F{i}() {{','\tvar x, y, z int','\tc1, c2 := b(), b()','\t_, _, _, _, _ = x, y, z, c1, c2']+ind(b)+['}','']
def bnd(d):
    o=[];
    for _ in range(R.randint(1,4)):
        r=R.random();v=R.choice('ijn');w=R.choice(['i','j','n','0','1','len(s)','len(s)-1','2'])
        idx=R.choice(['i','j','n','0','1','i+1','j-1'])
        cond=lambda:f'{R.choice("ijn")} {R.choice(["<","<=",">",">=","==","!="])} {R.choice(["i","j","n","0","1","len(s)","2"])}'
        if d and r<.45:
            c=R.choice([cond(),cond()+' && '+cond(),'i >= 0 && i < len(s)','j >= 0 && j < len(s)','!('+cond()+')',cond()+' || '+cond(),'len(s) > 1'])
            o+=[f'if {c} {{']+ind(bnd(d-1))+(['\treturn'] if R.random()<.25 else [])+['}']+(['else'] if False else [])
        elif d and r<.62:
            o+=[R.choice([f'for {v} = 0; {v} < len(s); {v}++ {{',f'for {v} = range s {{',f'for {v} = range n {{',f'for {v} = 1; {v} < {w}; {v}++ {{'])]+ind(bnd(d-1))+['\tif stop() {','\t\tbreak','\t}','}']
        elif r<.7:
            if idx in 'ij' or idx=='n':
                o+=[f'if {R.choice([idx+" >= 0 && "+idx+" < len(s)",idx+" >= 0 && len(s) > "+idx,"!("+idx+" < 0 || "+idx+" >= len(s))",idx+" > 0 && "+idx+" <= len(s)-1",idx+" >= 0 && "+idx+" <= len(s)" ])} {{',f'\tt += s[{idx}]','}']
            else:o+=['if len(s) > 1 {','\tt += s[%s]'%R.choice(['0','1','1','2']),'}']
        elif r<.76:o+=[f'for {v} = {R.choice(["0","1","0","-1"])}; {v} < len(s){R.choice(["","","-1"])}; {v}++ {{',f'\tt += s[{v}{R.choice(["","","+1","-1"])}]']+(ind(bnd(0)) if R.random()<.3 else [])+['\tif stop() {','\t\tbreak','\t}','}']
        elif r<.78:o+=[f't += s[{idx}]']
        elif r<.88:o+=[f'_ = s[{R.choice(["i","0","1","j"])}:{R.choice(["n","j","","len(s)"])}]']
        elif r<.89:o+=[f't += 10 / {R.choice("ijn")}' if R.random()<.5 else f't %= 7']
        elif r<.96:o+=[f'{v} = {w}']
        else:o+=[f'{v}{R.choice(["++","--"])}']
    return o
for i in range(N):
    L+=['//pact:nopanic',f'func G{i}(s []int, i, j, n int) {{','\tt := 0']+ind(bnd(R.randint(0,2)))+['\t_ = t','}','']

# ---- ownership: objects o1..o3, a bank b that locks one of them, a channel c
def own(d,st,lv):
    out=[]
    for _ in range(R.randint(1,5)):
        x=R.choice(['o1','o2','o3']); r=R.random(); wild=R.random()<Z[0]
        h=st[x]
        if d and r<.18:
            c=R.choice(['b()','k1','!k1']); a,e=dict(st),dict(st)
            p=own(d-1,a,lv+1); q=own(d-1,e,lv+1) if R.random()<.5 else []
            if a['m']!=e['m'] and not wild:
                for s2,l in((a,p),(e,q)):
                    if s2['m']: l+=unl(s2)
            for k in st: st[k]=a[k] if a[k]==e[k] else ('?' if k!='m' else None)
            out+=[f'if {c} {{']+ind(p)+(['} else {']+ind(q) if q else [])+['}']
        elif d and r<.24:
            a=dict(st); p=own(d-1,a,lv+1)
            if a['m']!=st['m'] and a['m']: p+=unl(a)
            for k in st: st[k]=st[k] if a[k]==st[k] else ('?' if k!='m' else None)
            out+=['for range 2 {']+ind(p)+['}']
        elif r<.36: st[x]='own'; out+=[f'{x} = &S{{}}',f'made({x})']
        elif r<.56:
            if h=='own' or wild: out+=[f'w({x})',f'{x}.n++']
        elif r<.66:
            if h in('own','frz') or wild: out+=[f'r({x})',f'_ = {x}.n']
        elif r<.71:
            if h=='own' or wild: st[x]='?'; out+=[f'snd({x})',f'c <- {x}']
        elif r<.77:
            y=R.choice(['o1','o2','o3'])
            if st['m'] is None or wild:
                out+=['select {',f'case t, ok := <-c:','\tif ok {','\t\trcv(t)','\t\tw(t)','\t\tt.n = 3',f'\t\t{y} = t','\t}','default:','}']; st[y]='?'
        elif r<.80:
            if h=='own' or wild: st[x]='frz'; out+=[f'frz({x})',f'//pact:freeze {x}']
        elif r<.84:
            if (h=='own' and not st['m']) or wild:
                st[x]='?'; st['b']=1; out+=[f'g = &Bank{{s: {x}}}',f'bld(g)']
        elif r<.92:
            if (st.get('b') and not st['m']) or wild:
                if R.random()<.65: st['m']='w'; out+=['g.mu.Lock()','lk(g)']
                else: st['m']='r'; out+=['g.mu.RLock()','rlk(g)']
                if R.random()<.4: st['m']='d'+st['m']; out+=['defer '+('g.mu.Unlock()' if st['m']=='dw' else 'g.mu.RUnlock()'),'defer '+('ulk(g)' if st['m']=='dw' else 'rulk(g)')]
        elif r<.96:
            if st['m'] or wild:
                if (st['m'] or '').endswith('w') or wild: out+=['w(g.s)','g.s.n++']
                else: out+=['r(g.s)','_ = g.s.n']
        elif r<.98: out+=unl(st)
        else:
            y=R.choice(['o1','o2','o3'])
            if x!=y: st[x]='?'; out+=[f'{x} = {y}']
    return out
def unl(st):
    m=st['m']; st['m']=None if m in('w','r') else m
    return ['ulk(g)','g.mu.Unlock()'] if m=='w' else ['rulk(g)','g.mu.RUnlock()'] if m=='r' else []
for i in range(N):
    Z[0]=R.choice([0,.02,.06,.15]); st=dict(o1='own',o2='own',o3='own',m=None,b=1)
    b=own(R.randint(0,2),st,0)
    if st['m'] in('w','r'): b+=unl(st)
    L+=[f'func H{i}(c Ch) {{','\to1, o2, o3 := &S{}, &S{}, &S{}','\tmade(o1)','\tmade(o2)','\tmade(o3)','\tg := &Bank{s: &S{}}','\tmade(g.s)','\tbld(g)','\tk1 := b()','\t_, _, _, _, _ = o1, o2, o3, g, k1']+ind(b)+['}','']

# ---- never: p must not be stored, returned or written to
def nev(d,ret):
    out=[]
    for _ in range(R.randint(1,4)):
        q=R.choice(['q1','q2','q3']); s1=R.choice(['p','q1','q2','q3']); r=R.random(); bad=R.random()<Z[0]
        if d and r<.2: out+=['if b() {']+ind(nev(d-1,ret))+['}']
        elif d and r<.27: out+=['for range 2 {']+ind(nev(d-1,ret))+['}']
        elif r<.40: out+=[f'{q} = {s1}[:len({s1})/2]']
        elif r<.46: out+=[f'{q} = append([]byte(nil), {s1}...)']
        elif r<.50: out+=[f'{q} = []byte(string({s1}))']
        elif r<.55: out+=[f'{q} = same({s1})']
        elif r<.60: out+=[f'lh.b = {s1}',f'{q} = lh.b']
        elif r<.64: out+=[f'{q} = func() []byte {{ return {s1} }}()']
        elif r<.68: out+=[f'{q}, {R.choice(["q1","q2","q3"]) if False else "_"} = two({s1})']
        elif r<.72: out+=[f'for _, e := range [][]byte{{{s1}}} {{',f'\t{q} = e','}']
        elif r<.76: out+=[f'switch t := any({s1}).(type) {{','case []byte:',f'\t{q} = t','}']
        elif r<.80: out+=[f'look({s1})']
        elif r<.84: out+=[f'copy(scratch[:], {s1})']
        elif bad or R.random()<.25:
            out+=[R.choice([f'gb = {s1}',f'gh.b = {s1}',f'gs = append(gs, {s1})',f'gf = func() []byte {{ return {s1} }}',f'gm["k"] = {s1}',f'gb = same({s1})',f'if len({s1}) > 0 {{ {s1}[0]++ }}',f'copy({s1}, "zz")',f'_ = append({s1}[:0], 7)',f'gp = &{s1}',f'ga = {s1}',f'keepit({s1})',f'return {s1}'])]
    return out
for i in range(N):
    Z[0]=R.choice([0,.03,.1])
    b=nev(R.randint(0,2),True)
    L+=['//pact:noescape p','//pact:never write(p)',f'func N{i}(p []byte) []byte {{','\tvar q1, q2, q3 []byte','\tvar lh holder','\tvar scratch [4]byte','\t_, _, _, _, _ = q1, q2, q3, lh, scratch']+ind(b)+['\treturn nil','}','']
L+=['var H = []func(c Ch){']+[f'\tH{i},' for i in range(N)]+['}','','var N = []func(p []byte) []byte{']+[f'\tN{i},' for i in range(N)]+['}','']
L+=['var F = []func(){']+[f'\tF{i},' for i in range(N)]+['}','','var G = []func(s []int, i, j, n int){']+[f'\tG{i},' for i in range(N)]+['}']
open('gen/gen.go','w').write('\n'.join(L)+'\n')
