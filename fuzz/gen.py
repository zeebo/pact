import random,sys
seed,N=int(sys.argv[1]),int(sys.argv[2]); R=random.Random(seed)
Z=[0]; cnt=[0]
def noisy(): return R.random()<Z[0]
# state of vars: o owned, d deferred, x dead/closed, p plain
def dis(v,l):
    l[v]='x'
    k=R.random()
    if k<.8: return [R.choice(['eat(%s)','rel(%s)','func() { eat(%s) }()','go eat(%s)'])%v]
    if noisy(): return ['select {',f'case sinkCh <- eatInt({v}):','default:',f'\teat({v})','}']
    return ['select {',f'case sinkCh <- eatInt({v}):','default:']+([f'\trel({v})'] if R.random()<.5 else [])+['}']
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
        return [R.choice([f'eat({v})',f'rel({v})',f'defer rel({v})','risky()',f'use({v})',f'{v} = mk()','return',f'ack({v})',f'{v} = {R.choice(["x","y"])}',f'func() {{ eat({v}) }}()',f'for range 2 {{ defer eat({v}) }}','{ rc := func() { recover() }; defer rc() }'])],False
    if r<.19:
        if free:v=R.choice(free);l[v]='o';return [f'{v} = mk()'],False
    elif r<.25:
        cnt[0]+=1;u=f'l{cnt[0]}';sc.append(u);l[u]='o';return [f'{u} := mk()',f'_ = {u}'],False
    elif r<.36:
        if own:return dis(R.choice(own),l),False
    elif r<.49:
        if own:
            v=R.choice(own);l[v]='d';k=R.random()
            if k<.32:return [f'defer rel({v})'],False
            if k<.48:l[v]='D';return [f'defer eat({v})'],False
            if k<.64:return ['defer func() {',f'\trel({v})','}()'],False
            if k<.80:return ['for range 2 {',f'\tdefer rel({v})','}'],False
            if k<.90:
                l[v]='D'
                return ['for range 2 {',f'\tdefer eat({v})','}'],False
            l[v]='o'
            return ['for range 2 {','\tu := mk()','\tdefer eat(u)','}'],False
    elif r<.58:
        if own and free:
            v,w=R.choice(own),R.choice(free);l[w]='o';l[v]='x';return [f'{w} = {v}'],False
    elif r<.64:
        a=[v for v in sc if l[v] in 'opx']
        if len(a)>1:
            v,w=R.sample(a,2);l[v],l[w]=l[w],l[v];return [f'{v}, {w} = {w}, {v}'],False
    elif r<.69:
        a=[v for v in sc if l[v] in 'od']
        if a:return [f'use({R.choice(a)})'],False
    elif r<.74:
        if not own or noisy():return ['risky()'],False
    elif r<.81:
        k=R.random()
        if k<.3:return ['if q, e := mke(); e == nil {','\t_ = q','\t'+R.choice(['eat(q)','rel(q)','defer rel(q)']),'}'],False
        if k<.55:return ['if q, e := mkeTyped(); e == nil {','\t_ = q','\t'+R.choice(['eat(q)','rel(q)','defer rel(q)']),'}'],False
        if k<.75 and own:
            w=R.choice(own); l[w]='D'
            return ['{','\tok := maybeFail() == nil','\tif ok {','\t\t'+R.choice([f'eat({w})',f'rel({w})',f'eat({w})\n\t\teat({w})']),'\t}','}'],False
        return ['{','\tvar err error','\tvar q int','\tq, err = mkeTyped()','\tif err == nil {','\t\t_ = q','\t\t'+R.choice(['eat(q)','rel(q)','defer rel(q)']),'\t}','}'],False
    elif r<.86:
        if noisy():return [f'syn({v})',f'ack({v})'],False
        return R.choice([[f'if syn({v}) {{',f'\tack({v})','}'],[f's{v} := syn({v})' if False else f'if ok := syn({v}); ok {{',f'\t{R.choice(["ack("+v+")","ack("+R.choice(sc)+")" if noisy() else "ack("+v+")"])}','}'],[f'if !syn({v}) {{']+ind(close(dict(l),sc))+['\treturn','}',f'ack({v})']]),False
    elif r<.90:
        a=dict(l);return ['if b() {']+ind(close(a,sc))+['\treturn','}'],False
    elif r<.93 and loop:return ['if b() {','\t'+R.choice(['break','continue']),'}'],False
    elif not own and r<.95:return ['if b() {','\tpanic(1)','}'],False
    elif r<.98:
        k=R.random()
        if k<.25:return ['func() {','\tdefer func() { recover() }()','\trisky()','}()'],False
        if k<.45:return ['func() {','\trc := func() { recover() }','\tdefer rc()','\trisky()','}()'],False
        if k<.65:return ['func() {','\tdefer func() { if false { recover() } }()','\trisky()','}()'],False
        if k<.85:return ['func() {','\tdefer func() { if b() { return }; recover() }()','\trisky()','}()'],False
        return ['func() {','\tdefer func() { if b() { recover() } }()','\trisky()','}()'],False
    elif r<1.0:
        return ['{','\trc := func() { recover() }','\tdefer rc()','}'],False
    return [f'_ = {v}'],False
L=[]
for i in range(N):
    Z[0]=R.choice([0,0,.04,.1]); l=dict(x='p',y='p',z='p');sc=['x','y','z']
    b,t=block(R.randint(0,3),False,R.randint(3,9),l,sc)
    if not t:b+=close(l,sc)
    helper=[]
    if R.random()<.3:
        b=['{',f'\tu := f{i}p()','\t'+R.choice(['eat(u)','defer rel(u)']),'}']+b
        if R.random()<.5:
            helper=['//pact:provides Open(v)',f'func f{i}p() (v int) {{','\tv = mk()','\tr := func() { recover() }','\tdefer r()','\trisky()','\treturn v','}','']
        else:
            helper=['//pact:provides Open(v)',f'func f{i}p() (v int) {{','\tr := func() { recover() }','\tdefer r()','\trisky()','\treturn mk()','}','']
    L+=[f'func F{i}() {{','\tvar x, y, z int','\tc1, c2 := b(), b()','\t_, _, _, _, _ = x, y, z, c1, c2']+ind(b)+['}','']+helper
def bnd(d,fatal):
    o=[];
    for _ in range(R.randint(1,4)):
        r=R.random();v=R.choice('ijn');w=R.choice(['i','j','n','0','1','len(s)','len(s)-1','2'])
        idx=R.choice(['i','j','n','0','1','i+1','j-1'])
        cond=lambda:f'{R.choice("ijn")} {R.choice(["<","<=",">",">=","==","!="])} {R.choice(["i","j","n","0","1","len(s)","2"])}'
        if d and r<.38:
            c=R.choice([cond(),cond()+' && '+cond(),'i >= 0 && i < len(s)','j >= 0 && j < len(s)','!('+cond()+')',cond()+' || '+cond(),'len(s) > 1'])
            o+=[f'if {c} {{']+ind(bnd(d-1,fatal))+(['\treturn'] if R.random()<.25 else [])+['}']+(['else'] if False else [])
        elif d and r<.52:
            o+=[R.choice([f'for {v} = 0; {v} < len(s); {v}++ {{',f'for {v} = range s {{',f'for {v} = range n {{',f'for {v} = 1; {v} < {w}; {v}++ {{'])]+ind(bnd(d-1,fatal))+['\tif stop() {','\t\tbreak','\t}','}']
        elif r<.60:
            if idx in 'ij' or idx=='n':
                o+=[f'if {R.choice([idx+" >= 0 && "+idx+" < len(s)",idx+" >= 0 && len(s) > "+idx,"!("+idx+" < 0 || "+idx+" >= len(s))",idx+" > 0 && "+idx+" <= len(s)-1",idx+" >= 0 && "+idx+" <= len(s)" ])} {{',f'\tt += s[{idx}]','}']
            else:o+=['if len(s) > 1 {','\tt += s[%s]'%R.choice(['0','1','1','2']),'}']
        elif r<.65:o+=[f'for {v} = {R.choice(["0","1","0","-1"])}; {v} < len(s){R.choice(["","","-1"])}; {v}++ {{',f'\tt += s[{v}{R.choice(["","","+1","-1"])}]']+(ind(bnd(0,fatal)) if R.random()<.3 else [])+['\tif stop() {','\t\tbreak','\t}','}']
        elif r<.68:o+=[f't += s[{idx}]']
        elif r<.74:o+=[f'_ = s[{R.choice(["i","0","1","j"])}:{R.choice(["n","j","","len(s)"])}]']
        elif r<.76:o+=[f't += 10 / {R.choice("ijn")}' if R.random()<.5 else f't %= 7']
        elif r<.92:
            k=R.randrange(22)
            if k==0:
                o+=R.choice([
                    ['{','\tvar x8 int8 = 127','\tif len(s) >= 128 {','\t\ty8 := x8 + 1','\t\tif y8 < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tvar u8 uint8 = 255','\tif len(s) >= 128 {','\t\tv8 := u8 + 1','\t\tif v8 == 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tif len(s) >= 128 {','\t\tx8 := int8(len(s))','\t\tif x8 < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tif len(s) >= 256 {','\t\tu8 := uint8(len(s))','\t\tif u8 == 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tvar x8 int8 = 100','\tif len(s) >= 128 {','\t\ty8 := x8 + 1','\t\tif y8 < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tif len(s) > 0 && len(s) < 128 {','\t\tx8 := int8(len(s))','\t\tif x8 < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tvar u8 uint8 = 10','\tif len(s) >= 128 {','\t\tv8 := u8 + 1','\t\tif v8 == 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                ])
            elif k==1:
                o+=R.choice([
                    ['{','\t_, ok := anyMap[any([]int{})]','\t_ = ok','}'],
                    ['{','\t_, ok := anyMap[any(s)]','\t_ = ok','}'],
                    ['{','\tvar k any = []int{1}','\tif b() {','\t\tk = 1','\t}','\t_, ok := anyMap[k]','\t_ = ok','}'],
                    ['{','\t_, ok := anyMap[any(i)]','\t_ = ok','}'],
                    ['{','\t_, ok := anyMap[any("k")]','\t_ = ok','}'],
                ])
            elif k==2:
                o+=R.choice([
                    ['{','\tvar eo embOuter','\t_ = eo.M()','}'],
                    ['{','\tvar eo embOuter','\tif b() {','\t\teo.embInner = &embInner{x: 1}','\t}','\t_ = eo.M()','}'],
                    ['{','\teo := embOuter{embInner: &embInner{x: 1}}','\t_ = eo.M()','}'],
                ])
            elif k==3:
                o+=R.choice([
                    ['_ = (*S).readVal(nil)'],
                    ['_ = (*embInner).readVal(nil)'],
                    ['{','\tvar p *embInner','\tif b() {','\t\tp = &embInner{x: 1}','\t}','\t_ = (*embInner).readVal(p)','}'],
                    ['_ = (*S).readVal(&S{n: 1})'],
                    ['_ = (*embInner).readVal(&embInner{x: 1})'],
                ])
            elif k==4:
                c=R.randrange(3)
                if c==0:
                    fatal[0]=True
                    o+=['{','\tvar fn func()','\tgo fn()','}']
                elif c==1:
                    fatal[0]=True
                    o+=['{','\tvar fn func()','\tif b() {','\t\tfn = func() {}','\t}','\tgo fn()','}']
                else:
                    o+=['{','\tfn := func() {}','\tgo fn()','}']
            elif k==5:
                o+=R.choice([
                    ['{','\tvar m *sync.Mutex','\tif b() {','\t\tm = &sync.Mutex{}','\t}','\tm.Lock()','\tm.Unlock()','}'],
                    ['{','\tvar m *sync.Mutex','\tm.Lock()','\tm.Unlock()','}'],
                    ['{','\tm := &sync.Mutex{}','\tm.Lock()','\tm.Unlock()','}'],
                    ['{','\tvar m *sync.Mutex','\tif b() {','\t\tm = &sync.Mutex{}','\t}','\tif m != nil {','\t\tm.Lock()','\t\tm.Unlock()','\t}','}'],
                ])
            elif k==6:
                o+=R.choice([
                    ['{','\tvar a any = badImpl{}','\ta.(safeIface).Do()','}'],
                    ['{','\tvar a any = badImpl{}','\tif si, ok := a.(safeIface); ok {','\t\tsi.Do()','\t}','}'],
                    ['{','\tvar a any = 1','\ta.(safeIface).Do()','}'],
                    ['{','\tvar a any = goodImpl{}','\tif si, ok := a.(safeIface); ok {','\t\tsi.Do()','\t}','}'],
                    ['{','\tvar si safeIface = goodImpl{}','\tsi.Do()','}'],
                ])
            elif k==7:
                o+=R.choice([
                    ['{','\ta := i & 3','\tif len(s) >= 4 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := i & 3','\tif len(s) >= 3 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := i & -1','\tif len(s) >= 4 {','\t\tt += s[a]','\t}','}'],
                    ['{','\tu := uint8(i)','\ta := int(u >> 6)','\tif len(s) >= 4 {','\t\tt += s[a]','\t}','}'],
                    ['{','\tu := uint8(i)','\ta := int(u >> 6)','\tif len(s) >= 3 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := (i & 1) * 2','\tif len(s) >= 3 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := (i & 1) * 2','\tif len(s) >= 2 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := i / 2','\tif i >= -2 && i <= 4 {','\t\tif a < -1 || a > 2 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tif i >= -2 && i <= 4 {','\t\ta := i / 2','\t\tif a < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\ta := (i & 1) + (j & 1)','\tif len(s) >= 3 {','\t\tt += s[a]','\t}','}'],
                    ['{','\ta := (i & 1) - (j & 1)','\tif len(s) >= 3 {','\t\tt += s[a]','\t}','}'],
                    ['{','\tif i >= 0 && j >= 0 && len(s) > 0 {','\t\ta := min(i, len(s)-1)','\t\tt += s[a]','\t}','}'],
                    ['{','\tif len(s) > 0 {','\t\ta := min(i, len(s)-1)','\t\tt += s[a]','\t}','}'],
                    ['{','\tif i <= j && i != j && j <= len(s) && i >= 0 {','\t\tt += s[i]','\t}','}'],
                    ['{','\tif i <= j && j <= len(s) && i >= 0 {','\t\tt += s[i]','\t}','}'],
                ])
            elif k==8:
                o+=R.choice([
                    ['{','\tk := 0','\tif b() {','\t\tk = 2','\t} else {','\t\tk = 3','\t}','\tif len(s) >= 4 {','\t\tt += s[k]','\t}','}'],
                    ['{','\tk := 0','\tif b() {','\t\tk = 2','\t} else {','\t\tk = 4','\t}','\tif len(s) >= 4 {','\t\tt += s[k]','\t}','}'],
                    ['{','\tvar x8 int8 = 100','\tif b() {','\t\tx8 = 60','\t}','\ty8 := x8 + x8','\tif y8 < 0 {','\t\tpanic(1)','\t}','}'],
                    ['{','\tvar x8 int8 = 50','\tif b() {','\t\tx8 = 60','\t}','\ty8 := x8 + x8','\tif y8 < 0 {','\t\tpanic(1)','\t}','}'],
                ])
            elif k==9:
                o+=R.choice([
                    ['{','\tif len(s) >= 3 {','\t\tsub := s[1:3:3]','\t\tt += sub[1]','\t}','}'],
                    ['{','\tif len(s) >= 3 {','\t\tsub := s[1:3:3]','\t\tt += sub[2]','\t}','}'],
                    ['{','\tif len(s) >= 3 {','\t\tsub := s[:2:2]','\t\t_ = sub[:3]','\t}','}'],
                    ['{','\tif len(s) >= 2 {','\t\ta := [2]int(s)','\t\tt += a[1]','\t}','}'],
                    ['{','\ta := [2]int(s)','\tt += a[1]','}'],
                    ['{','\tif len(s) >= 2 {','\t\tp := (*[2]int)(s)','\t\tt += p[1]','\t}','}'],
                    ['{','\tvar ns []int','\tif b() {','\t\tns = []int{}','\t}','\tp := (*[0]int)(ns)','\t_ = *p','}'],
                    ['{','\tvar p *[2]int','\tif b() {','\t\tp = &[2]int{1, 2}','\t}','\tt += p[0]','}'],
                    ['{','\tp := &[2]int{1, 2}','\tt += p[i&1]','}'],
                    ['{','\tt += int("abcd"[i&3])','}'],
                    ['{','\tt += int("abcd"[i&7])','}'],
                ])
            elif k==10:
                o+=R.choice([
                    ['{','\tm := make([]int, i&3)','\t_ = m','}'],
                    ['{','\tm := make([]int, i)','\t_ = m','}'],
                    ['{','\tm := make([]int, i&3, j&3)','\t_ = m','}'],
                    ['{','\tm := make([]int, i&3, 4)','\t_ = m','}'],
                ])
            elif k==11:
                o+=R.choice([
                    ['{','\tbs := []byte("abcd")','\tif i >= 0 && i <= len(bs) {','\t\t_ = unsafe.String(unsafe.SliceData(bs), i)','\t}','}'],
                    ['{','\tbs := []byte("abcd")','\t_ = unsafe.String(unsafe.SliceData(bs), i)','}'],
                    ['{','\tbs := []byte("abcd")','\tp := unsafe.SliceData(bs)','\tbs = nil','\t_ = unsafe.String(p, len(bs))','}'],
                    ['{','\tvar bs []byte','\t_ = unsafe.String(unsafe.SliceData(bs), 0)','}'],
                    ['{','\tvar bs []byte','\t_ = unsafe.String(unsafe.SliceData(bs), 1)','}'],
                    ['{','\tstr := "abcd"','\tif i >= 0 && i <= len(str) {','\t\t_ = unsafe.Slice(unsafe.StringData(str), i)','\t}','}'],
                    ['{','\tstr := "abcd"','\t_ = unsafe.Slice(unsafe.StringData(str), 5)','}'],
                ])
            elif k==12:
                o+=R.choice([
                    ['{','\tt += infAdd(i, j)','}'],
                    ['{','\tv := 1','\tt += infDeref(&v)','}'],
                    ['{','\tvar p *int','\tif b() {','\t\tv := 1','\t\tp = &v','\t}','\tt += infDeref(p)','}'],
                    ['{','\tinfCall(func() { t += 1 })','}'],
                    ['{','\tinfCall(func() { panic("x") })','}'],
                    ['{','\tvar fn func()','\tif b() {','\t\tfn = func() {}','\t}','\tinfCall(fn)','}'],
                    ['{','\tif len(s) >= 3 {','\t\tt += infThird(s)','\t}','}'],
                    ['{','\tif len(s) >= 2 {','\t\tt += infThird(s)','\t}','}'],
                    ['{','\tk := infBounded(i)','\tif len(s) >= 4 {','\t\tt += s[k]','\t}','}'],
                    ['{','\tk := infBounded(i)','\tif len(s) >= 3 {','\t\tt += s[k]','\t}','}'],
                    ['{','\tk := infSignedBounded(i)','\tif len(s) >= 3 {','\t\tt += s[k]','\t}','}'],
                    ['{','\tp := infNewInt()','\tt += *p','}'],
                    ['{','\tp := infMaybeNil(b())','\tt += *p','}'],
                ])
            elif k==13:
                o+=R.choice([
                    ['{','\tu := unclosedFieldStruct{ch: make(chan int, 1)}','\tu.ch <- 1','}'],
                    ['{','\tc := &closedFieldStruct{ch: make(chan int, 1)}','\tif b() {','\t\tcloseFieldStruct(c)','\t}','\tc.ch <- 1','}'],
                    ['{','\tsc := make(safeCh, 1)','\tsc <- 1','}'],
                ])
            elif k==14:
                o+=R.choice([
                    ['{','\tps := invSlice{1, 2}','\tt += 10 / ps[0]','}'],
                    ['{','\tps := invSlice{1, 2}','\tps[0] = 0','\tt += 10 / ps[0]','}'],
                    ['{','\tps := invSlice{1, 2}','\tfor _, el := range ps {','\t\tt += 10 / el','\t}','}'],
                    ['{','\tps := invSlice{1, 2}','\tps = slices.Insert(ps, 0, 3)','\tfor _, el := range ps {','\t\tt += 10 / el','\t}','}'],
                    ['{','\tps := invSlice{1, 2}','\tps = slices.Insert(ps, 0, 0)','\tfor _, el := range ps {','\t\tt += 10 / el','\t}','}'],
                    ['{','\tps := invSlice{1, 2}','\tps = slices.Insert(ps, 0, s...)','\tfor _, el := range ps {','\t\tt += 10 / el','\t}','}'],
                    ['{','\tps := invSlice(s)','\tfor _, el := range ps {','\t\tt += 10 / el','\t}','}'],
                ])
            elif k==15:
                o+=R.choice([
                    ['{','\tpm := invMap{"a": 2}','\tif v, ok := pm["a"]; ok {','\t\tt += 10 / v','\t}','}'],
                    ['{','\tpm := invMap{"a": 2}','\tv := pm["z"]','\tt += 10 / v','}'],
                    ['{','\tpm := invMap{"a": 2}','\tpm["b"] = 0','\tif v, ok := pm["b"]; ok {','\t\tt += 10 / v','\t}','}'],
                    ['{','\tpm := invMap{"a": 2}','\tfor _, v := range pm {','\t\tt += 10 / v','\t}','}'],
                    ['{','\tpm := invMap{"a": 2}','\traw := map[string]int{"b": 0}','\tmaps.Copy(pm, raw)','\tif v, ok := pm["b"]; ok {','\t\tt += 10 / v','\t}','}'],
                    ['{','\tpm := invMap{"a": 2}','\tmc := maps.Clone(pm)','\tif v, ok := mc["a"]; ok {','\t\tt += 10 / v','\t}','}'],
                ])
            elif k==16:
                o+=R.choice([
                    ['{','\tsp := invSpan{lo: 1, hi: 3}','\tif sp.lo > sp.hi {','\t\tpanic(1)','\t}','}'],
                    ['{','\tsp := invSpan{lo: 5, hi: 2}','\tif sp.lo > sp.hi {','\t\tpanic(1)','\t}','}'],
                    ['{','\tbx := invBox{x: 3}','\tt += 10 / bx.Get()','}'],
                    ['{','\tvar bx invBox','\tt += 10 / bx.Get()','}'],
                    ['{','\tbx := invBox{x: 3}','\tlo := invBox{x: 2}','\t//pact:assume RGen(bx)','\tcheckRGen(lo)','\t_ = bx','}'],
                    ['{','\tbx := invBox{x: 2}','\thi := invBox{x: 5}','\t//pact:assume RGen(bx)','\tcheckRGen(hi)','\t_ = bx','}'],
                ])
            elif k==17:
                o+=R.choice([
                    ['{','\t//pact:invariant d > 0','\td := 1','\tif b() {','\t\td = 2','\t}','\tt += 10 / d','}'],
                    ['{','\t//pact:invariant d > 0','\td := 1','\tif b() {','\t\td = 0','\t}','\tt += 10 / d','}'],
                    ['{','\t//pact:invariant idx >= 0 && idx <= len(s)','\tfor idx := 0; idx < len(s); idx++ {','\t\tt += s[idx]','\t}','}'],
                    ['{','\tk := -1','\t//pact:invariant k >= 0','\tfor idx := 0; idx < len(s); idx++ {','\t\tif k < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tk := 0','\t//pact:invariant k >= 0','\tfor idx := 0; idx < len(s); idx++ {','\t\tif k < 0 {','\t\t\tpanic(1)','\t\t}','\t\tk--','\t}','}'],
                ])
            elif k==18:
                o+=R.choice([
                    ['{','\t//pact:requires x > 0','\t//pact:provides result0 > 0','\t//pact:nopanic','\tf := func(x int) int { return x }','\tv := f(2)','\tt += 10 / v','}'],
                    ['{','\t//pact:requires x > 0','\t//pact:provides result0 > 0','\t//pact:nopanic','\tf := func(x int) int { return x }','\tv := f(i)','\tt += 10 / v','}'],
                    ['{','\t//pact:provides result0 > 0','\t//pact:nopanic','\tf := func() int { return 0 }','\tv := f()','\tt += 10 / v','}'],
                ])
            elif k==19:
                o+=R.choice([
                    ['{','\tok := maybeFail() == nil','\tif ok {','\t\tt += 10 / i','\t}','}'],
                    ['{','\tif len(s) > 1 {','\t\tsub := slices.Clone(s)[1:]','\t\tt += sub[0]','\t}','}'],
                    ['{','\tif len(s) > 1 {','\t\tsub := slices.Clone(s)[1:]','\t\tt += 10 / i','\t\t_ = sub','\t}','}'],
                    ['{','\tvar dst map[string]int','\tsrc := map[string]int{"a": 1}','\tmaps.Copy(dst, src)','}'],
                    ['{','\tdst := map[string]int{}','\tsrc := map[string]int{"a": 1}','\tmaps.Copy(dst, src)','}'],
                ])
            elif k==20:
                o+=R.choice([
                    ['{','\tvar a, c any','\ta, c = fuzzTwoInts()','\tif a != c {','\t\tpanic(1)','\t}','}'],
                    ['{','\ta2 := int64(254) / 2','\tvar b8 int8 = 127','\tif int64(b8) == a2 {','\t\ty8 := b8 + 1','\t\tif y8 < 0 {','\t\t\tpanic(1)','\t\t}','\t}','}'],
                    ['{','\tx := 1','\tx += func() int { x = 100; return 1 }()','\tif x != 2 {','\t\tpanic(1)','\t}','}'],
                    ['{','\tx := 1','\tif x != fuzzSet100(&x) {','\t\tpanic(1)','\t}','}'],
                    ['{','\ta, c := 0, 0','\tx := 1','\ta, c = x, func() int { x = 100; return 1 }()','\t_ = c','\tif a != 1 {','\t\tpanic(1)','\t}','}'],
                    ['{','\tif len(s) > 0 {','\t\tk := 100','\t\tk, s[k] = 0, 1','\t}','}'],
                    ['{','\tif len(s) > 0 {','\t\tk := 0','\t\tk, s[k] = 100, 1','\t}','}'],
                    ['{','\tvar p *int','\tv := 1','\tp, *p = &v, 2','}'],
                    ['{','\tn64 := uint64(1) << 63','\tx := int(^uint(0) >> 1)','\tfor range n64 {','\t\tif x >= 0 && uint64(x) < n64 {','\t\t\ty := x + 1','\t\t\tif y < 0 {','\t\t\t\tpanic(1)','\t\t\t}','\t\t}','\t\tbreak','\t}','}'],
                    ['{','\tbx := &invBox{x: 3}','\traw := (*rawBox)(bx)','\traw.x = 0','\tt += 10 / bx.x','}'],
                    ['{','\tps := invSlice{1, 2}','\talias := ps','\t_ = slices.Delete(ps, 0, 1)','\tt += 10 / alias[1]','}'],
                ])
            else:
                h=R.randrange(20)
                parg=R.choice(['&v','&v','&v','nil','mp'])
                farg=R.choice(['func() {}','func() {}','func() {}','func() { panic("cb") }','nil'])
                use=R.choice(['t += r','if len(s) >= 4 { t += s[r] }','if len(s) >= 3 { t += s[r] }','t += *rp','if rp != nil { t += *rp }'])
                guard=R.choice(['','if len(s) >= 3 {','if len(s) >= 4 {'])
                body=['\tv := 1','\tvar mp *int','\tif b() {','\t\tmp = &v','\t}','\t_ = mp',f'\tr, rp := gHelp{h}(s, {parg}, {farg}, i, 3)','\t_, _ = r, rp',f'\t{use}']
                if guard:
                    o+=['{','\t'+guard]+['\t'+ln for ln in body]+['\t}','}']
                else:
                    o+=['{']+body+['}']
        elif r<.96:o+=[f'{v} = {w}']
        else:o+=[f'{v}{R.choice(["++","--"])}']
    return o
for h in range(20):
    hb=['\tif depth <= 0 {']
    if R.random()<.85:
        hb+=['\t\tv := 0','\t\treturn 0, &v']
    else:
        hb+=['\t\treturn 0, nil']
    hb+=['\t}','\tacc := 0']
    for _ in range(R.randint(1,2)):
        c=R.randrange(10)
        if c in (0,1):
            hb+=R.choice([['\tacc += *p'],['\tif p != nil {','\t\tacc += *p','\t}']])
        elif c in (2,3):
            hb+=R.choice([['\tfn()'],['\tif fn != nil {','\t\tfn()','\t}']])
        elif c in (4,5):
            hb+=R.choice([['\tacc += s[0]'],['\tacc += s[2]'],['\tif len(s) >= 2 {','\t\tacc += s[1]','\t}'],['\tacc += s[i&1]']])
        elif c in (6,7):
            m=R.randrange(20)
            sarg=R.choice(['s','s','s[1:]'])
            hb+=[f'\tif b() {{',f'\t\treturn gHelp{m}({sarg}, p, fn, i, depth-1)','\t}']
        elif c==8:
            hb+=R.choice([['\tif b() {','\t\tpanic("h")','\t}'],['\tif b() {','\t\tv := acc','\t\treturn i & 3, &v','\t}']])
        else:
            hb+=['\tif b() {','\t\treturn 2, p','\t}']
    ret=R.choice([
        ['\tretv := acc','\treturn i & 3, &retv'],
        ['\tretv := acc','\treturn 1, &retv'],
        ['\treturn i & 3, p'],
        ['\treturn i & 7, nil'],
        ['\treturn i, p'],
    ])
    hb+=['\t_ = acc']+ret
    L+=[f'func gHelp{h}(s []int, p *int, fn func(), i int, depth int) (int, *int) {{']+hb+['}','']
g_fatal=[]
for i in range(N):
    fatal=[False]
    gbod=bnd(R.randint(0,2),fatal)
    if fatal[0]: g_fatal.append(i)
    L+=['//pact:nopanic',f'func G{i}(s []int, i, j, n int) {{','\tt := 0']+ind(gbod)+['\t_ = t','}','']

# ---- ownership: objects o1..o3, a bank b that locks one of them, a channel c
def own(d,st,lv):
    out=[]
    for _ in range(R.randint(1,5)):
        x=R.choice(['o1','o2','o3']); r=R.random(); wild=R.random()<Z[0]
        h=st[x]
        if d and r<.16:
            c=R.choice(['b()','k1','!k1']); a,e=dict(st),dict(st)
            p=own(d-1,a,lv+1); q=own(d-1,e,lv+1) if R.random()<.5 else []
            if a['m']!=e['m'] and not wild:
                for s2,l in((a,p),(e,q)):
                    if s2['m']: l+=unl(s2)
            for k in st: st[k]=a[k] if a[k]==e[k] else ('?' if k!='m' else None)
            out+=[f'if {c} {{']+ind(p)+(['} else {']+ind(q) if q else [])+['}']
        elif d and r<.21:
            a=dict(st); p=own(d-1,a,lv+1)
            if a['m']!=st['m'] and a['m']: p+=unl(a)
            for k in st: st[k]=st[k] if a[k]==st[k] else ('?' if k!='m' else None)
            out+=['for range 2 {']+ind(p)+['}']
        elif r<.31: st[x]='own'; out+=[f'{x} = &S{{}}',f'made({x})']
        elif r<.48:
            if h=='own' or wild: out+=[f'w({x})',f'{x}.n++']
        elif r<.56:
            if h in('own','frz') or wild: out+=[f'r({x})',f'_ = {x}.n']
        elif r<.61:
            if h=='own' or wild: st[x]='?'; out+=[f'snd({x})',f'c <- {x}']
        elif r<.66:
            y=R.choice(['o1','o2','o3'])
            if st['m'] is None or wild:
                out+=['select {',f'case t, ok := <-c:','\tif ok {','\t\trcv(t)','\t\tw(t)','\t\tt.n = 3',f'\t\t{y} = t','\t}','default:','}']; st[y]='?'
        elif r<.69:
            if h=='own' or wild: st[x]='frz'; out+=[f'frz({x})',f'//pact:turn Own({x}) into Frozen({x})']
        elif r<.73:
            if (h=='own' and not st['m']) or wild:
                st[x]='?'; st['b']=1; out+=[f'g = &Bank{{s: {x}}}',f'bld(g)']
        elif r<.80:
            if (st.get('b') and not st['m']) or wild:
                if R.random()<.65: st['m']='w'; out+=['g.mu.Lock()','lk(g)']
                else: st['m']='r'; out+=['g.mu.RLock()','rlk(g)']
                if R.random()<.4: st['m']='d'+st['m']; out+=['defer '+('g.mu.Unlock()' if st['m']=='dw' else 'g.mu.RUnlock()'),'defer '+('ulk(g)' if st['m']=='dw' else 'rulk(g)')]
        elif r<.84:
            if st['m'] or wild:
                if (st['m'] or '').endswith('w') or wild: out+=['w(g.s)','g.s.n++']
                else: out+=['r(g.s)','_ = g.s.n']
        elif r<.86: out+=unl(st)
        elif r<.91:
            if wild or R.random()<.5:
                out+=R.choice([
                    ['{','\tub := new(UnguardedBank)','\tub.mu.Lock()','\tuseTok(ub.k)','\tub.mu.Unlock()','}'],
                    ['{','\tvar ub UnguardedBank','\tub.mu.Lock()','\tuseTok(ub.k)','\tub.mu.Unlock()','}'],
                    ['{','\tub := &UnguardedBank{}','\tub.mu.Lock()','\tuseTok(ub.k)','\tub.mu.Unlock()','}'],
                ])
            else:
                out+=['{','\tk := mkTok()','\tub := &UnguardedBank{k: k}','\tub.mu.Lock()','\tuseTok(ub.k)','\tub.mu.Unlock()','}']
        elif r<.95:
            k=R.randrange(5)
            if k==0 and (st['m'] is None or wild):
                out+=['{','\tb2 := *g','\tg.mu.Lock()','\tlk(g)','\tb2.mu.Lock()','\tlk(&b2)','\tulk(&b2)','\tb2.mu.Unlock()','\tulk(g)','\tg.mu.Unlock()','}']
            elif k==1:
                out+=['{','\tvar b1 Bank','\tb2 := b1','\t_ = b2','}']
            elif k==2 and (h=='own' or wild):
                st[x]='?'
                out+=['{',f'\tb1 := Bank{{s: {x}}}','\tbld(&b1)','\tb2 := b1','\tb1.mu.Lock()','\tlk(&b1)','\tb2.mu.Lock()','\tlk(&b2)','\tulk(&b2)','\tb2.mu.Unlock()','\tulk(&b1)','\tb1.mu.Unlock()','}']
            elif k==3:
                out+=['{','\tvar ub UnguardedBank','\tub2 := ub','\tub.mu.Lock()','\tuseTok(ub.k)','\tub2.mu.Lock()','\tuseTok(ub2.k)','\tub2.mu.Unlock()','\tub.mu.Unlock()','}']
            elif st['m'] is None:
                out+=['{','\tb2 := g','\tb2.mu.Lock()','\tlk(b2)','\tw(b2.s)','\tb2.s.n++','\tulk(b2)','\tb2.mu.Unlock()','}']
        elif r<.99:
            k=R.randrange(3)
            if k==0:
                out+=['{','\to := &EmbS{}','\tmadeEmb(o)','\to.Mutate()','}']
            elif k==1:
                out+=['{','\to := &EmbS{}','\tmadeEmb(o)','\tfrzEmb(o)','\t//pact:turn Own(o) into FrozenEmb(o)','\to.Mutate()','}']
            else:
                out+=['{','\to := &EmbS{}','\tmadeEmb(o)','\tdropEmb(o)','\to.Mutate()','}']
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
    helper=[]
    if R.random()<.35:
        k=R.randrange(4)
        if k==0:
            b=['{','\tg.mu.RLock()','\trlk(g)',f'\th{i}sneak(g.s)','\trulk(g)','\tg.mu.RUnlock()','}']+b
            helper=['//pact:borrows read Own(s)',f'func h{i}sneak(s *S) {{','\tsneakSpawn()','\tgo func() {','\t\t<-sneakGo','\t\tr(s)','\t\t_ = s.n','\t\tsneakAck <- struct{}{}','\t}()','}','']
        elif k==1:
            b=['{','\tg.mu.RLock()','\trlk(g)',f'\th{i}sneak(g.s)','\trulk(g)','\tg.mu.RUnlock()','}']+b
            helper=['//pact:borrows read Own(s)',f'func h{i}sneak(s *S) {{','\tsneakSpawn()','\tgo func() {','\t\t//pact:requires read Own(s)','\t\t<-sneakGo','\t\tr(s)','\t\t_ = s.n','\t\tsneakAck <- struct{}{}','\t}()','}','']
        elif k==2:
            b=['{','\tg.mu.RLock()','\trlk(g)',f'\th{i}sneak(g.s)','\trulk(g)','\tg.mu.RUnlock()','}']+b
            helper=['//pact:borrows read Own(s)',f'func h{i}sneak(s *S) {{','\tr(s)','\t_ = s.n','}','']
        else:
            b=['{','\tf := &S{}','\tmade(f)','\tfrz(f)','\t//pact:turn Own(f) into Frozen(f)',f'\th{i}sneak(f)','}']+b
            helper=['//pact:requires Frozen(s)',f'func h{i}sneak(s *S) {{','\tsneakSpawn()','\tgo func() {','\t\t<-sneakGo','\t\tr(s)','\t\t_ = s.n','\t\tsneakAck <- struct{}{}','\t}()','}','']
    L+=[f'func H{i}(c Ch) {{','\to1, o2, o3 := &S{}, &S{}, &S{}','\tmade(o1)','\tmade(o2)','\tmade(o3)','\tg := &Bank{s: &S{}}','\tmade(g.s)','\tbld(g)','\tk1 := b()','\t_, _, _, _, _ = o1, o2, o3, g, k1']+ind(b)+['}','']+helper

# ---- never: p must not be stored, returned or written to
def nev(d,deny):
    out=[]
    for _ in range(R.randint(1,4)):
        q=R.choice(['q1','q2','q3']); s1=R.choice(['p','q1','q2','q3']); r=R.random(); bad=R.random()<Z[0]
        if d and r<.16: out+=['if b() {']+ind(nev(d-1,deny))+['}']
        elif d and r<.22: out+=['for range 2 {']+ind(nev(d-1,deny))+['}']
        elif r<.30: out+=[f'{q} = {s1}[:len({s1})/2]']
        elif r<.34: out+=[f'{q} = append([]byte(nil), {s1}...)']
        elif r<.37: out+=[f'{q} = []byte(string({s1}))']
        elif r<.41: out+=[f'{q} = same({s1})']
        elif r<.45: out+=[f'lh.b = {s1}',f'{q} = lh.b']
        elif r<.49: out+=[R.choice([f'{q} = func() []byte {{ return {s1} }}()',f'{q} = func(x []byte) []byte {{ return x }}({s1})',f'func(x []byte) {{ _ = len(x) }}({s1})'])]
        elif r<.53: out+=[R.choice([f'{q}, _ = two({s1})',f'_ = peekPair(two({s1}))'])]
        elif r<.57: out+=R.choice([[f'for _, e := range [][]byte{{{s1}}} {{',f'\t{q} = e','}'],[f'for _, {q} = range [][]byte{{{s1}}} {{}}']])
        elif r<.60: out+=[f'switch t := any({s1}).(type) {{','case []byte:',f'\t{q} = t','}']
        elif r<.63: out+=[f'look({s1})']
        elif r<.66: out+=[f'copy(scratch[:], {s1})']
        elif r<.70: out+=[R.choice([f'{q} = *new({s1})',f'{{ np := new({s1}); _ = len(*np) }}'])]
        elif r<.74: out+=[R.choice([f'{{ bw := &bufWrap{{b: {s1}}}; f := bw.Peek; _ = f() }}',f'{{ locCap := make([][]byte, 0, 4); _ = append(locCap, {s1}) }}',f'defer func() {{ res = append([]byte(nil), {s1}...) }}()',f'select {{ case {q} = <-pCh: default: }}'])]
        else:
            writes=[
                [f'if len({s1}) > 0 {{ {s1}[0]++ }}'],
                [f'copy({s1}, "zz")'],
                [f'_ = append({s1}[:0], 7)'],
                [f'func(x []byte) {{ if len(x) > 0 {{ x[0] = 1 }} }}({s1})'],
                ['func(x []byte) { x[0] = 1 }(p)'],
                ['{',f'\tbw := &bufWrap{{b: {s1}}}','\tf := bw.Mutate','\tf()','}'],
                ['{',f'\tnp := new({s1})','\tif len(*np) > 0 {','\t\t(*np)[0] = 1','\t}','}'],
                [f'writePair(two({s1}))'],
            ]
            stores=[
                [f'gb = {s1}'],
                [f'gh.b = {s1}'],
                [f'gs = append(gs, {s1})'],
                [f'_ = append(gsCap, {s1})'],
                [f'gf = func() []byte {{ return {s1} }}'],
                ['{',f'\tbw := &bufWrap{{b: {s1}}}','\tgf = bw.Get','}'],
                [f'gm["k"] = {s1}'],
                [f'gb = same({s1})'],
                [f'gp = &{s1}'],
                [f'gp = new({s1})'],
                [f'ga = {s1}'],
                [f'keepit({s1})'],
                [f'func(x []byte) {{ gb = x }}({s1})'],
                [f'for _, gb = range [][]byte{{{s1}}} {{}}'],
                [f'for _, gh.b = range [][]byte{{{s1}}} {{}}'],
                ['select {',f'case pCh <- {s1}:','default:','}'],
                ['select {',f'case pCh <- {s1}:',f'\t{q} = <-pCh','default:','}'],
                ['{','\tlc := make(chan []byte, 1)',f'\tlc <- {s1}',f'\t{q} = <-lc','}'],
                [f'takePair(two({s1}))'],
            ]
            rets=[
                [f'return {s1}'],
                [f'return *new({s1})'],
                [f'defer func() {{ res = {s1} }}()'],
                ['if b() {',f'\tdefer func() {{ res = {s1} }}()','\treturn nil','}'],
            ]
            allowed=[]
            forbidden=[]
            for kind,pool in (('write',writes),('store',stores),('return',rets)):
                if kind in deny: forbidden+=pool
                else: allowed+=pool
            if (bad or R.random()<.2) and forbidden:
                out+=R.choice(forbidden)
            elif allowed:
                out+=R.choice(allowed)
    return out
n_modes=[
    (['//pact:never write(p)'],'CheckWrite',{'write'}),
    (['//pact:never return(p)'],'CheckReturn',{'return'}),
    (['//pact:never store(p)'],'CheckStore',{'store'}),
    (['//pact:noescape p','//pact:never write(p)'],'CheckWrite | CheckReturn | CheckStore',{'write','return','store'}),
]
n_flags=[]
for i in range(N):
    Z[0]=R.choice([0,0,.04,.15])
    dirs,fl,deny=n_modes[i%len(n_modes)]
    n_flags.append(fl)
    b=nev(R.randint(0,2),deny)
    L+=dirs+[f'func N{i}(p []byte) (res []byte) {{','\tvar q1, q2, q3 []byte','\tvar lh holder','\tvar scratch [4]byte','\t_, _, _, _, _ = q1, q2, q3, lh, scratch']+ind(b)+['\treturn nil','}','']

# ---- confined + guarded anonymous inline structs + iterator views ----
def c_unl(st):
    m=st['m']; st['m']=None if m in('w','r') else m
    if m=='w':
        st['ba']=st['ma']=st['na']=False
        return ['cUlk(cs)','cs.mu.Unlock()']
    if m=='r':
        st['ba']=st['ma']=st['na']=False
        return ['cRUlk(cs)','cs.mu.RUnlock()']
    return []

def conf(d,st):
    out=[]
    for _ in range(R.randint(2,5)):
        r=R.random(); wild=R.random()<Z[0]
        m=st['m']
        if d and r<.14:
            a,e=dict(st),dict(st)
            p=conf(d-1,a); q=conf(d-1,e) if R.random()<.5 else []
            if a['m']!=e['m'] and not wild:
                for s2,l in ((a,p),(e,q)):
                    if s2['m'] in ('w','r'): l+=c_unl(s2)
            for k in st: st[k]=a[k] if a[k]==e[k] else (None if k=='m' else False)
            out+=['if b() {']+ind(p)+(['} else {']+ind(q) if q else [])+['}']
        elif d and r<.20:
            a=dict(st); p=conf(d-1,a)
            if a['m']!=st['m'] and a['m'] in ('w','r') and not wild:
                p+=c_unl(a)
            for k in st: st[k]=st[k] if a[k]==st[k] else (None if k=='m' else False)
            out+=['for range 2 {']+ind(p)+['}']
        elif r<.32:
            if m is None or wild:
                if R.random()<.55:
                    st['m']='w'; out+=['cs.mu.Lock()','cLk(cs)']
                    if R.random()<.35:
                        st['m']='dw'; out+=['defer cs.mu.Unlock()','defer cUlk(cs)']
                else:
                    st['m']='r'; out+=['cs.mu.RLock()','cRLk(cs)']
                    if R.random()<.35:
                        st['m']='dr'; out+=['defer cs.mu.RUnlock()','defer cRUlk(cs)']
        elif r<.40:
            if m in ('w','r'): out+=c_unl(st)
        elif r<.48:
            # Guarded anonymous struct reads/writes and reads/writes helpers
            if m in ('w','dw') or wild:
                out+=[R.choice(['cs.writeHelper()','cCheckWrite(cs)\n\tcs.mu.n++'])]
            elif m in ('r','dr'):
                out+=[R.choice(['_ = cs.readHelper()','cCheckRead(cs)\n\t_ = cs.mu.n'])]
        elif r<.58:
            # Read confined fields into local aliases or clone safely
            if m is not None or wild:
                k=R.randrange(7)
                if k==0:
                    st['ba']=True; out+=['lb = cs.mu.buf','cInspectBuf(lb)']
                elif k==1:
                    st['ma']=True; out+=['lm = cs.mu.m','cInspectMap(lm)']
                elif k==2:
                    st['na']=True; out+=['ln = cs.mu.node','cInspectNode(ln)']
                elif k==3:
                    out+=['retB = bytes.Clone(cs.mu.buf)']
                elif k==4:
                    out+=['retM = maps.Clone(cs.mu.m)']
                elif k==5:
                    st['ba']=True; out+=['lb = cs.bufView()','cInspectBuf(lb)']
                else:
                    st['ba']=True; out+=['if len(cs.mu.buf) > 0 {','\tlb = cs.mu.buf[:1]','\tcInspectBuf(lb)','}']
        elif r<.68:
            # Access aliases (valid if live, invalid if unlocked or stale after relock)
            if st['ba'] or wild:
                out+=R.choice([
                    ['cInspectBuf(lb)','_ = cReadBufNoEsc(lb)'],
                    ['if len(lb) > 0 {','\t_ = lb[0]','}'],
                    ['cInspectBuf(lb[:len(lb)])'],
                    ['defer func() {','\tcInspectBuf(lb)','}()'],
                ])
            elif st['ma'] or wild:
                out+=R.choice([
                    ['cInspectMap(lm)','_ = cReadMapPtrNoEsc(&lm)'],
                    ['if lm != nil {','\t_ = lm["a"]','}'],
                ])
            elif st['na'] or wild:
                out+=['cInspectNode(ln)','_ = ln.Get()']
        elif r<.76:
            # Mutate confined fields / aliases (requires write lock and writable view)
            if m in ('w','dw') or wild:
                k=R.randrange(6)
                if k==0:
                    out+=['if len(cs.mu.buf) > 0 {','\tcs.mu.buf[0] = \'z\'','}']
                elif k==1:
                    out+=['cs.mu.buf = append(cs.mu.buf, \'a\')']
                elif k==2:
                    out+=['if cs.mu.m != nil {','\tcs.mu.m["k"] = 3','}']
                elif k==3:
                    out+=['if cs.mu.node != nil {','\tcs.mu.node.Set(5)','}']
                elif k==4:
                    out+=['_ = append(lb, \'q\')' if wild else 'cs.mu.buf = append(cs.mu.buf[:0], \'q\')']
                else:
                    out+=['cWriteBufNoEsc(lb)' if wild else 'cWriteMapPtrNoEsc(&lm)' if (st['ma'] and m in ('w','dw')) else 'cs.mu.buf = []byte("ok")']
        elif r<.83:
            # Ingress into confined fields (fresh vs external vs aliased)
            if m in ('w','dw') or wild:
                if wild:
                    out+=R.choice([
                        ['cs.mu.buf = cExtBuf'],
                        ['cs.mu.m = cExtMap'],
                        ['cs.mu.node = cExtNode'],
                        ['{','\tfb := []byte("leak")','\tcEscBuf = fb','\tcs.mu.buf = fb','}'],
                        ['{','\tfm := map[string]int{"a": 1}','\tcEscMap = fm','\tcs.mu.m = fm','}'],
                        ['cs.mu.buf = lb'],
                    ])
                else:
                    out+=R.choice([
                        ['cs.mu.buf = []byte("fresh")'],
                        ['cs.mu.buf = bytes.Clone(cExtBuf)'],
                        ['cs.mu.m = map[string]int{"a": 7}'],
                        ['cs.mu.m = maps.Clone(cExtMap)'],
                        ['cs.mu.node = &cNode{v: 3}'],
                        ['if cs.mu.node != nil {','\t_ = cs.mu.node.Get()','} else {','\tretB = nil','}'],
                    ])
        elif r<.92:
            # Iterator confined read views (both []byte and value struct CMVCCKey)
            k=R.randrange(6)
            if k==0:
                out+=[
                    'for ok := it.First(); ok; ok = it.Next() {',
                    '\tk := it.UnsafeKey()',
                    '\tcInspectBuf(k)',
                    '\tretB = bytes.Clone(k)',
                    '\tif stop() {',
                    '\t\tbreak',
                    '\t}',
                    '}',
                    'it.Close()',
                ]
            elif k==1:
                out+=[
                    'for ok := it.First(); ok; ok = it.Next() {',
                    '\tmk := it.UnsafeMVCCKey()',
                    '\tcInspectBuf(mk.Key)',
                    '\t_ = mk.TS.Wall',
                    '\t_ = mk.Clone()',
                    '\tif stop() {',
                    '\t\tbreak',
                    '\t}',
                    '}',
                    'it.Close()',
                ]
            elif k==2 and wild:
                # Stale iterator view across loop Next()
                out+=[
                    '{',
                    '\tvar prev []byte',
                    '\tfor ok := it.First(); ok; ok = it.Next() {',
                    '\t\tif prev != nil {',
                    '\t\t\tcInspectBuf(prev)',
                    '\t\t}',
                    '\t\tprev = it.UnsafeKey()',
                    '\t\tif stop() {',
                    '\t\t\tbreak',
                    '\t\t}',
                    '\t}',
                    '\tit.Close()',
                    '}',
                ]
            elif k==3 and wild:
                # Stale CMVCCKey across Next() or write to read-only view or closure relock
                out+=R.choice([
                    ['if it.First() {','\tmk := it.UnsafeMVCCKey()','\tif it.Next() {','\t\tcInspectBuf(mk.Key)','\t}','\tit.Close()','}'],
                    ['if it.First() {','\tk := it.UnsafeKey()','\tif len(k) > 0 {','\t\tk[0] = \'!\'','\t}','\tit.Close()','}'],
                    ['if it.First() {','\tmk := it.UnsafeMVCCKey()','\tif len(mk.Key) > 0 {','\t\tmk.Key[0] = \'!\'','\t}','\tit.Close()','}'],
                    ['if it.First() {','\tk := it.UnsafeKey()','\tcEscFn = func() byte {','\t\tif it.First() {','\t\t\tcInspectBuf(k)','\t\t\tif len(k) > 0 {','\t\t\t\treturn k[0]','\t\t\t}','\t\t}','\t\treturn 0','\t}','\tit.Close()','}'],
                ])
            elif k==4 and wild:
                # Escape iterator view via return/global/channel/any
                out+=R.choice([
                    ['if it.First() {','\tretB = it.UnsafeKey()','\tit.Close()','}'],
                    ['if it.First() {','\tcEscBuf = it.UnsafeMVCCKey().Key','\tit.Close()','}'],
                    ['if it.First() {','\tcEscSlice = append(cEscSlice, it.UnsafeKey())','\tit.Close()','}'],
                    ['if it.First() {','\tcEscAny = it.UnsafeKey()','\tit.Close()','}'],
                ])
            else:
                # Safe timestamp extraction across Next()
                out+=[
                    '{',
                    '\tvar ts CTimestamp',
                    '\tif it.First() {',
                    '\t\tmk := it.UnsafeMVCCKey()',
                    '\t\tts = mk.TS',
                    '\t\tit.Next()',
                    '\t\t_ = ts.Wall',
                    '\t\tit.Close()',
                    '\t}',
                    '}',
                ]
        else:
            # Noisy escapes, struct copies, & lvalueAddr bypass attempts
            if wild:
                out+=R.choice([
                    ['cEscBuf = lb'],
                    ['cEscMap = lm'],
                    ['cEscNode = ln'],
                    ['retB = lb'],
                    ['retM = lm'],
                    ['cEscSlice = append(cEscSlice, lb)'],
                    ['select {','case cEscCh <- cs.mu.buf:','default:','}'] if m is not None else ['select {','case cEscCh <- lb:','default:','}'],
                    ['cEscAny = lb'],
                    ['{','\tvar bx any = lb','\tswitch v := bx.(type) {','\tcase []byte:','\t\tcEscBuf = v','\t}','}'],
                    ['if b() {','\tcs.mu.Lock()','\tcLk(cs)','\tdefer func(p []byte) { cEscBuf = p }(cs.mu.buf)','\tcUlk(cs)','\tcs.mu.Unlock()','}'] if m is None else ['cEscBuf = cs.mu.buf'],
                    ['cEscFn = func() byte {','\tcs.mu.RLock()','\tcRLk(cs)','\tdefer cs.mu.RUnlock()','\tdefer cRUlk(cs)','\tcInspectBuf(lb)','\tif len(lb) > 0 {','\t\treturn lb[0]','\t}','\treturn 0','}'],
                    ['cEscIntP = &cs.mu.arr[0]'],
                    ['cEscIntP = &cs.mu.arr[:][0]'],
                    ['cEscIntP = &cs.mu.sub.x'],
                    ['cEscIntP = &cs.mu.n'],
                    ['{','\tcs2 := *cs','\t_ = cs2','}'],
                ])
            elif m in ('w','dw'):
                out+=['if cs.mu.node != nil {','\t_ = cs.mu.node.Get()','}']
    return out

c_single_faults=[
    ['cs.mu.Lock()','cLk(cs)','select {','case cEscCh <- cs.mu.buf:','default:','}','cUlk(cs)','cs.mu.Unlock()'],
    ['cs.mu.Lock()','cLk(cs)','var bx any = cs.mu.buf','switch v := bx.(type) {','case []byte:','\tretB = v','}','cUlk(cs)','cs.mu.Unlock()'],
    ['if it.First() {','\tvar bx any = it.UnsafeKey()','\tswitch v := bx.(type) {','\tcase []byte:','\t\tretB = v','\t}','\tit.Close()','}'],
    ['if b() {','\tcs.mu.Lock()','\tcLk(cs)','\tdefer cInspectBuf(cs.mu.buf)','\tcUlk(cs)','\tcs.mu.Unlock()','}'],
    ['for range 2 {','\tcs.mu.Lock()','\tcLk(cs)','\tdefer cInspectBuf(cs.mu.buf)','\tcUlk(cs)','\tcs.mu.Unlock()','}'],
    ['cs.mu.Lock()','cLk(cs)','lb = cs.mu.buf','cUlk(cs)','cs.mu.Unlock()','cs.mu.Lock()','cLk(cs)','cInspectBuf(lb)','cUlk(cs)','cs.mu.Unlock()'],
    ['var prev []byte','for ok := it.First(); ok; ok = it.Next() {','\tif prev != nil {','\t\tcInspectBuf(prev)','\t}','\tprev = it.UnsafeKey()','\tif stop() {','\t\tbreak','\t}','}','it.Close()'],
    ['if it.First() {','\tmk := it.UnsafeMVCCKey()','\tif it.Next() {','\t\tcInspectBuf(mk.Key)','\t}','\tit.Close()','}'],
    ['if it.First() {','\tk := it.UnsafeKey()','\tcEscFn = func() byte {','\t\tif it.First() {','\t\t\tcInspectBuf(k)','\t\t\tif len(k) > 0 {','\t\t\t\treturn k[0]','\t\t\t}','\t\t}','\t\treturn 0','\t}','\tit.Close()','}'],
    ['cs.mu.Lock()','cLk(cs)','cEscIntP = &cs.mu.arr[0]','cUlk(cs)','cs.mu.Unlock()'],
    ['cs.mu.Lock()','cLk(cs)','cEscIntP = &cs.mu.sub.x','cUlk(cs)','cs.mu.Unlock()'],
]

for i in range(N):
    if i < len(c_single_faults):
        b = c_single_faults[i]
    else:
        Z[0]=R.choice([0,.06,.16,.30])
        st=dict(m=None,ba=False,ma=False,na=False)
        b=conf(R.randint(0,2),st)
        if st['m'] in ('w','r'): b+=c_unl(st)
    L+=[f'func C{i}(cs *CStore, it *CIter) ([]byte, map[string]int) {{','\tvar lb []byte','\tvar lm map[string]int','\tvar ln *cNode','\tvar retB []byte','\tvar retM map[string]int','\t_, _, _ = lb, lm, ln']+ind(b)+['\treturn retB, retM','}','']

L+=['var H = []func(c Ch){']+[f'\tH{i},' for i in range(N)]+['}','','var N = []func(p []byte) []byte{']+[f'\tN{i},' for i in range(N)]+['}','']
L+=['var C = []func(cs *CStore, it *CIter) ([]byte, map[string]int){']+[f'\tC{i},' for i in range(N)]+['}','']
L+=['var NFlags = []int{']+[f'\t{fl},' for fl in n_flags]+['}','']
L+=['var GMayFatal = map[int]bool{']+[f'\t{i}: true,' for i in g_fatal]+['}','']
L+=['var F = []func(){']+[f'\tF{i},' for i in range(N)]+['}','','var G = []func(s []int, i, j, n int){']+[f'\tG{i},' for i in range(N)]+['}']
body='\n'.join(L)
hdr=['package gen','']
imps=[]
if 'bytes.' in body:
    imps.append('"bytes"')
if 'maps.' in body:
    imps.append('"maps"')
if 'slices.' in body:
    imps.append('"slices"')
if 'sync.' in body:
    imps.append('"sync"')
if 'unsafe.' in body:
    imps.append('"unsafe"')
if imps:
    hdr+=['import (']+['\t'+x for x in imps]+[')','']
open('gen/gen.go','w').write('\n'.join(hdr)+body+'\n')
