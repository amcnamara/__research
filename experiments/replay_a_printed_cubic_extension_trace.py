"""A checker for the binary proof file. No solver or producer imports.

The old names are ranked by their absolute values. The transcript appends
fresh gate names, then indexes zero, all old and new clause polynomials,
the field equations in order and finally the derived lines in order.
"""
from itertools import product


def check(test):
    if not test:
        raise ValueError("illegal binary proof")


def remap(rows):
    rows=tuple(tuple(row) for row in rows)
    check(all(len(row)==3 and all(type(a) is int and a for a in row)
              and len(set(map(abs,row)))==3 for row in rows))
    ids=sorted({abs(a) for row in rows for a in row})
    use={a:i+1 for i,a in enumerate(ids)}
    return ids,[tuple(use[a] if a>0 else -use[-a] for a in row) for row in rows]


def additions(rows,transcript):
    ids,canonical=remap(rows)
    height=[0]*(len(ids)+1)
    pad=transcript['pad']
    check(type(pad) is int and 0<abs(pad)<=len(ids))
    extra=[]
    for op,x,y,z in transcript['gates']:
        check(op in ('and','xor') and all(type(a) is int for a in (x,y,z)))
        check(z==len(height) and 0<abs(x)<z and 0<abs(y)<z and abs(x)!=abs(y))
        height.append(int(op=='and')+max(height[abs(x)],height[abs(y)]))
        if op=='and':
            check(abs(pad) not in (abs(x),abs(y)))
            extra.extend([(-x,-y,z),(x,-z,pad),(y,-z,pad)])
        else:
            # The three signed values should have even parity.
            for a,b,c in product((0,1),repeat=3):
                if a^b^c:
                    extra.append((-x if a else x,-y if b else y,-z if c else z))
    return ids,canonical,extra,height


def lift_word(rows,w,transcript):
    """Test totality on any given physical assignment, before using a proof."""
    ids,old,new,_=additions(rows,transcript)
    values=[0]+[w[a] for a in ids]
    def bit(x):
        return values[abs(x)]^(x<0)
    check(all(any(bit(a) for a in row) for row in old))
    for op,x,y,z in transcript['gates']:
        values.append(bit(x)&bit(y) if op=='and' else bit(x)^bit(y))
    return all(any(bit(a) for a in row) for row in new)


def excluded(row):
    # For negative literals the corresponding variable is required.
    must=[-i for i in row if i<0]
    may=[i for i in row if i>0]
    return {tuple(sorted(must+[i for i,t in zip(may,flags) if t]))
            for flags in product((0,1),repeat=len(may))}


def verify(rows,transcript,*,affine_targets=None):
    """Raise on malformed data. Finitely many operations, no degree reduction."""
    ids,old,new,height=additions(rows,transcript)
    lines=[set()]+[excluded(row) for row in old+new]
    lines.extend({(i,),(i,i)} for i in range(1,len(height)))
    work=0
    for terms in transcript['steps']:
        check(terms)
        value=set()
        count=0
        for i,q in terms:
            check(type(i) is int and 0<=i<len(lines) and q)
            for m in q:
                check(len(m)<=3 and all(type(j) is int and 0<j<len(height) for j in m))
                count+=1+len(m)
                for t in lines[i]:
                    check(len(t)+len(m)<=3)
                    value.symmetric_difference_update((tuple(sorted((*t,*m))),))
        lines.append(value)
        work+=count-1
    if affine_targets is None:
        check(transcript['steps'] and lines[-1]=={()})
    else:
        # The caller supplies each target on old ranked bits. An output
        # index alone never weakens the default refutation check.
        check(affine_targets and len(affine_targets)==len(transcript['outputs']))
        for goal,i in zip(affine_targets,transcript['outputs']):
            check(type(i) is int and 0<=i<len(lines))
            check(all(not m or (len(m)==1 and type(m[0]) is int and
                                0<m[0]<=len(ids)) for m in goal))
            check(lines[i]==set(map(tuple,goal)))
    return dict(input=len(old),added=len(new),variables=len(height)-1,
                depth=max(height),lines=len(transcript['steps']),operations=work)
