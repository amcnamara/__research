"""Stream the original canonical port layout at large addresses.

Every record (u,v,p) represents all thirty signed comparisons between
free bundles u,v. Lane zero has target p and all other lanes target zero.
The 14 internal comparisons and the final two addresses remain explicit.
This uses the fixed numbered frame of numbered_measurements_for_unbalanced_prism_guards,
with repeated clauses implicit. It grants no selector, service or graph data.
"""

from types import SimpleNamespace

import numpy as np

from check_the_guarded_split_twice_at_the_numbered_prism_marker import data
from coupled_flows_from_the_numbered_prism_marker import require
from linear_positive_triples_on_a_programmable_prism import Program,Split
from packed_names_for_both_paths_on_the_six_regular_guard import calibration
from three_positive_uses_for_a_guarded_prism_marker import default_word,three_use_marker


def compile_program(n,rows,inverted):
    """The two usual splits with the default supplied by indexed bits."""
    a = three_use_marker(n,rows,0)
    b = a.old.marker
    w = default_word(a.old)
    bits = [0]+list(map(int,format(w,"b").zfill(a.old.variables)[::-1]))
    bits.extend(1-bits[i] for i,j in sorted(a.complement.items(),key=lambda ij:ij[1]))
    def ordered(row,marker,bit):
        t = tuple(sorted(row,key=lambda x:(1-bit(x),x!=marker)))
        require(tuple(map(bit,t))==(1,0,0),"wrong default")
        return t
    raw = list(a.rows)
    t = next(i for i,row in enumerate(raw) if b in row)
    raw[0],raw[t] = raw[t],raw[0]
    cells = [ordered(row,b,bits.__getitem__) for row in raw]
    j = cells.index((a.complement[b],b,b+1))
    cells[0],cells[j] = cells[j],cells[0]
    first = Split(cells,inverted).program
    def standard(i):
        return int((i-1)%9 in (0,4,8))
    order = [ordered(row,first.marker,standard) for part in first.parts() for row in part]
    return Split(order,inverted,by_color=True).program


def chunks(n):
    for i in range(0,n,65536):
        yield np.arange(i,min(i+65536,n),dtype=np.int64)


class Layout:
    def __init__(self,m):
        self.m = m
        self.v = v = 9*m
        self.side = 2*((3+3*v+5)//6)
        self.n = 38*self.side
        self.links = 4*v+2
        self.spare = 3*self.side-3-3*v
        require(0<self.n<2**31,"use wider bundle indices")
        self.free_from = 1+self.n

    def base(self,e):
        return 2*self.side+12*e

    def left(self,e):
        # NetworkX circular_ladder_graph order, including both closing links.
        second = e-2*self.side
        return np.where(second<0,1-(np.maximum(0,(e-1)//2)&1),
                        np.maximum(0,second-1)&1)

    def active(self,e):
        return self.base(e)+5*(1-self.left(e))

    def probe(self,inverted):
        return int(self.active(4 if inverted else 10)+2)

    def local(self,inverted):
        start = self.free_from+30*self.probe(inverted)
        return (tuple((start+2*j,start+2*j+1,int(not j and inverted)) for j in range(14)),
                (start+28,start+29))

    def groups(self,i,successor):
        # Source i appears once in each of the three service partitions.
        # This is the inverse of Program.parts, evaluated at a source ordinal.
        first = self.active(3+2*i)
        second = self.active(4+2*i)
        base = 3+2*self.v
        t = i%3
        a = 3*(i//9)+t
        b = i//3
        c = np.where(t==0,successor[b],3*(b//3)+(b%3+np.where(t==1,1,-1))%3)
        positions = np.array([5,6,3])
        zero = np.zeros_like(i)
        return np.stack((
            np.stack((first+2,second+3,zero),axis=1),
            np.stack((first+3,self.active(base+a)+positions[b%3],zero),axis=1),
            np.stack((first+4,self.active(base+self.v//3+b)+positions[t],zero),axis=1),
            np.stack((second+4,self.active(base+2*self.v//3+c)+positions[(-t)%3],zero+1),axis=1)),
            axis=1)

    def calibration_rows(self):
        return [(self.base(0)+10,self.base(1),0),(self.base(0)+11,self.base(2),0)]

    def runs(self,program):
        require(program.m==self.m and program.advances(3),"expected three service classes")
        yield from self.program_runs(program)

    def program_runs(self,program):
        """The measured wiring also accepts longer successor cycles."""
        require(program.m==self.m,"wrong number of service blocks")
        yield np.array(self.calibration_rows())
        backward = np.argsort(program.successor)
        for i in chunks(self.v):
            yield self.groups(i,backward).reshape(-1,3)

    def numbers(self,runs):
        return self.free_from+30*runs[:,:2].astype(np.int64)

    def expand(self,runs):
        """Expand selected chunks to individual numbered comparisons."""
        out = np.zeros((len(runs),30,3),dtype=np.int64)
        out[:,:,:2] = self.numbers(runs)[:,None,:]+np.arange(30)[None,:,None]
        out[:,0,2] = runs[:,2]
        return out.reshape(-1,3)

def permuted(layout,program):
    rng = np.random.default_rng(809789)
    for a in layout.runs(program):
        rng.shuffle(a)
        a[::2,:2] = a[::2,1::-1].copy()
        yield a


def local_rows(rows):
    return sorted((min(a,b),max(a,b),c) for a,b,c in rows)


def read_program(n,runs,local,taps):
    """Read the calibration, source links and three services in arbitrary order."""
    require(n>0 and n%76==0,"bad frame")
    # 3*side=3+27*m+spare, with 0 or 3 spare links.
    m = (3*(n//38)-3)//27
    layout = Layout(m)
    require(n==layout.n and m%3==0,"expected minimal measured frame")
    inv, = (b for b in (False,True)
            if (local_rows(local),sorted(taps))==(local_rows(layout.local(b)[0]),
                                                  sorted(layout.local(b)[1])))
    v = layout.v
    by_source = np.full((v,4,3),-1,dtype=np.int32)
    calibration_seen = []
    count = 0
    for a in runs:
        require(a.ndim==2 and a.shape[1]==3 and np.issubdtype(a.dtype,np.integer),
                "expected run triplets")
        left = a[:,:2].min(axis=1).astype(np.int64)
        right = a[:,:2].max(axis=1).astype(np.int64)
        require(np.all((left>=0)&(right<n)) and np.all(a[:,2]<=1) and np.all(a[:,2]>=0),
                "invalid comparison")
        first = (left-2*layout.side)//12
        fixed = first==0
        count += len(a)
        require(count<=layout.links,"too many links")
        calibration_seen.extend(zip(left[fixed],right[fixed],a[fixed,2]))
        first = first[~fixed]
        x = (first-3)//2
        seq = np.where(first%2, left[~fixed]-layout.active(first)-2,3)
        require(np.all((x>=0)&(x<v)&(seq>=0)&(seq<=3)),"wrong source slot")
        by_source[x,seq,0] = left[~fixed]
        by_source[x,seq,1] = right[~fixed]
        by_source[x,seq,2] = a[~fixed,2]
    require(count==layout.links and sorted(calibration_seen)==layout.calibration_rows(),
            "bad calibration")
    # Every observed slot is checked, so an overwritten duplicate also leaves a hole.
    dest = ((by_source[::3,3,1]-2*layout.side)//12)-(3+2*v+2*v//3)
    require(np.array_equal(np.sort(dest),np.arange(3*m)),"missing tag address")
    for i in chunks(v):
        require(np.array_equal(by_source[i],layout.groups(i,dest)),"altered comparison")
    return Program(tuple(map(int,np.argsort(dest))),inv)


def read(n,runs,local,taps):
    program = read_program(n,runs,local,taps)
    require(program.advances(3),"not a three-cycle program")
    return program


def acquire(program):
    """Control only. read() gets numbered comparisons and no program object."""
    layout = Layout(program.m)
    local,taps = layout.local(program.inverted)
    regained = read(layout.n,permuted(layout,program),local[::-1],taps[::-1])
    require(regained==program,"failed to recover the measured program")
    return data(SimpleNamespace(program=regained))


def check_small():
    from numbered_measurements_for_unbalanced_prism_guards import measurements
    from packed_names_for_both_paths_on_the_six_regular_guard import actual_program
    for inv in (False,True):
        for m in (3,6,9,12,39):
            program = Program(tuple((i+m)%(3*m) for i in range(3*m)),inv)
            layout = Layout(m)
            size,pairs,taps = measurements(program)
            local,output = layout.local(inv)
            expanded = np.concatenate([layout.expand(a) for a in layout.runs(program)]+[local])
            def sorted_rows(a):
                return a[np.argsort(a[:,0])]
            assert (size,taps)==(layout.n,output)
            assert np.array_equal(sorted_rows(expanded),sorted_rows(pairs))
            assert acquire(program).inverted==inv
        for f in (((1,2),),((1,-1,2),(-2,))):
            assert compile_program(2,f,inv)==actual_program(2,f,inv)
    print("verified ten physical measurement lists and four complete compiler comparisons")

def verify_return(program,selection,marked):
    require(program.advances(3),"expected three service classes")
    return verify_program_return(program,selection,marked)


def verify_program_return(program,selection,marked):
    """Restore a physical floor representative and rescore every comparison.

    Use one 12-bit filling per old edge. Only lane zero is used on ordinary
    free bundles. The tapped bundle also uses its final free lane.
    """
    layout = Layout(program.m)
    v = layout.v
    nxt = np.asarray(program.successor,dtype=np.int32)
    active = np.asarray(selection,dtype=np.int32)
    hits = np.concatenate((active,nxt[active],nxt[nxt[active]]))
    require(np.array_equal(np.sort(hits//3),np.arange(program.m)),"uncovered service")
    service = np.zeros(v,dtype=np.uint8)
    for k in range(3):
        service[9*(hits//3)+3*((hits+k)%3)+k] = 1
    require(service[program.marker-1]^program.inverted==marked,"wrong output")
    need = np.zeros(3*layout.side,dtype=np.uint8)
    need[3:3+2*v:2] = service+1
    need[4:3+2*v:2] = 2-service
    # Program.parts in destination order, independently of the run indexing.
    for a in chunks(3*program.m):
        x = a//3*3
        for part,cols in enumerate((
                [9*(a//3)+3*j+a%3 for j in range(3)],
                [3*a+j for j in range(3)],
                [3*nxt[a],3*(x+(a+1)%3)+2,3*(x+(a-1)%3)+1])):
            values = service[np.stack(cols,axis=1)]
            require(np.all(values.sum(axis=1)==1),"bad service")
            need[3+2*v+part*(v//3)+a] = 3+values.argmax(axis=1)
    fills = calibration()
    digit = np.array([[fills[b,k][0] for k in range(-1,5)] for b in (0,1)],dtype=np.uint16)
    wire = np.empty(len(need),dtype=np.uint16)
    for edges in chunks(len(need)):
        wire[edges] = digit[layout.left(edges),need[edges]]

    def lane_zero(site):
        e,j = np.divmod(site-2*layout.side,12)
        return (wire[e]>>j)&1

    tap = layout.probe(program.inverted)
    for rows in layout.program_runs(program):
        a,b,p = rows.T
        require(np.all((a!=tap)&(b!=tap)) and
                np.array_equal(lane_zero(a)^lane_zero(b),p),"bad measured links")
    z = int(program.inverted)|(int(marked)<<29)
    require(z.bit_count()%2==lane_zero(tap),"tap parity")
    local,output = layout.local(program.inverted)
    def read_lane(x):
        return (z>>(x-layout.free_from-30*tap))&1
    require(all((read_lane(a)^read_lane(b))==p for a,b,p in local),"bad local pair")
    return tuple(map(read_lane,output))
