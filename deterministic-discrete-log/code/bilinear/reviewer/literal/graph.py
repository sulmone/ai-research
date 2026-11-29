"""Literal uniform Boolean network for one selected tuple of residue bits.

A core gate returns unique output words or rejects. complete() adds bounded
equality trees, caps, and one two-port equality subdivision per connection.
"""
from collections import defaultdict
from dataclasses import dataclass
from itertools import chain


def unpack(bits,widths):
    words=[]
    i=0
    for w in widths:
        words.append(sum(bits[i+j]<<j for j in range(w)))
        i+=w
    return words


@dataclass
class Gate:
    op:str
    inputs:tuple
    outputs:tuple
    data:tuple

    def ports(self):
        return tuple(chain.from_iterable(self.inputs+self.outputs))

    def values(self,words):
        if self.op=='transform':
            mod,matrix=self.data
            if any(x>=mod for x in words):
                return None
            return [sum(c*x for c,x in zip(row,words))%mod for row in matrix]
        if self.op=='point':
            mod,=self.data
            return [words[0]*words[1]%mod] if max(words)<mod else None
        if self.op=='carry':
            k,mod=self.data
            if max(words)>=mod:
                return None
            carry,digit=divmod(sum(words),1<<k)
            if digit.bit_length()>len(self.outputs[0]) or carry.bit_length()>len(self.outputs[1]):
                return None
            return [digit,carry]
        if self.op=='borrow':
            bit,=self.data
            return [int(words[0]<bit+words[1])]
        if self.op=='pin':
            return [] if words[0]==self.data[0] else None
        if self.op=='weight':
            p,base,offset,bit=self.data
            v=pow(base,words[0]<<offset,p)
            return [] if ((v>>bit)&1) else None
        raise ValueError(self.op)

    def entry(self,bits):
        words=unpack(bits,[len(w) for w in self.inputs+self.outputs])
        cut=len(self.inputs)
        return int(self.values(words[:cut])==words[cut:])


class Network:
    def __init__(self):
        self.nbits=0
        self.gates=[]
        self.external=()

    def allocate(self,width):
        word=tuple(range(self.nbits,self.nbits+width))
        self.nbits+=width
        return word

    def gate(self,op,inputs,widths,data):
        out=tuple(self.allocate(w) for w in widths)
        self.gates.append(Gate(op,tuple(inputs),out,tuple(data)))
        return out

    def assignment(self,i,j):
        bits=[None]*self.nbits
        for value,word in zip((i,j),self.external):
            if value<0 or value.bit_length()>len(word):
                raise ValueError("input does not fit the word")
            for k,pos in enumerate(word):
                bits[pos]=(value>>k)&1
        ok=True
        for gate in self.gates:
            words=[sum(bits[w]<<k for k,w in enumerate(word)) for word in gate.inputs]
            vals=gate.values(words)
            if vals is None:
                if gate.outputs:
                    raise ValueError("unexpected invalid arithmetic trace")
                ok=False
                continue
            for word,value in zip(gate.outputs,vals):
                assert value.bit_length()<=len(word)
                for k,pos in enumerate(word):
                    bits[pos]=(value>>k)&1
        assert None not in bits
        return bits,ok


def transform(net,xs,root,L1,L2,J,scale=1):
    q=(1<<J)+1
    first=[]
    for j2 in range(L2):
        matrix=tuple(tuple(pow(root,L2*j1*t1,q) for j1 in range(L1)) for t1 in range(L1))
        first.append(net.gate('transform',[xs[L2*j1+j2] for j1 in range(L1)],
                              [J+1]*L1,(q,matrix)))
    out=[None]*(L1*L2)
    for t1 in range(L1):
        matrix=tuple(tuple(scale*pow(root,j2*t1+L1*j2*t2,q)%q for j2 in range(L2))
                     for t2 in range(L2))
        group=net.gate('transform',[first[j2][t1] for j2 in range(L2)],[J+1]*L2,(q,matrix))
        for t2,word in enumerate(group):
            out[t1+L1*t2]=word
    return out


def multiplier(net,i,j):
    b=len(i)
    J=1
    while J*J<64*(b+1):
        J*=2
    k=J//4
    n0=(b+k-1)//k
    L=1<<(2*n0-1).bit_length()
    L1=1<<((L.bit_length()-1)//2)
    L2=L//L1
    q=(1<<J)+1
    root=pow(2,2*J//L,q)
    def limbs(word):
        return [word[k*r:k*(r+1)] for r in range(n0)]+[()]*(L-n0)
    A=transform(net,limbs(i),root,L1,L2,J)
    B=transform(net,limbs(j),root,L1,L2,J)
    C=[net.gate('point',[a,b],[J+1],(q,))[0] for a,b in zip(A,B)]
    coeff=transform(net,C,pow(root,-1,q),L1,L2,J,pow(L,-1,q))
    z=[]
    carry=()
    for r in range(2*n0):
        keep=max(0,min(k,2*b-r*k))
        digit,carry=net.gate('carry',[coeff[r],carry],[keep,J+1 if r+1<2*n0 else 0],(k,q))
        z.extend(digit)
    assert len(z)==2*b
    return tuple(z)


def less(net,word,bound):
    borrow=()
    for k,pos in enumerate(word):
        borrow=net.gate('borrow',[(pos,),borrow],[1],((bound>>k)&1,))[0]
    net.gate('pin',[borrow],[],(1,))


def build(p,a,h,limit,pin,width,selection):
    n=p-1
    b=n.bit_length()
    if not(1<=a<p and 1<=h<p and 0<=limit<=n and 1<=width):
        raise ValueError("invalid query")
    net=Network()
    i,j=net.allocate(b),net.allocate(b)
    net.external=(i,j)
    z=multiplier(net,i,j)
    less(net,i,limit)
    less(net,j,n)
    if pin is not None:
        net.gate('pin',[(i[pin],)],[],(1,))
    which=iter(selection)
    for word,base in ((j,h),(z,pow(a,-1,p))):
        for s in range(0,len(word),width):
            k=next(which)
            if not 0<=k<b:
                raise ValueError("out-of-range weight bit")
            net.gate('weight',[word[s:s+width]],[],(p,base,s,k))
    if next(which,None) is not None:
        raise ValueError("extra bit choice")
    return net,z


def complete(net):
    # Entries contain (kind, logical source bit per port); the physical edges
    # below refer to individual port occurrences, including parallel edges.
    vertices=[('gate',g.ports()) for g in net.gates]
    locations=defaultdict(list)
    for v,(_,ports) in enumerate(vertices):
        for j,w in enumerate(ports):
            locations[w].append((v,j))
    assert len(locations)==net.nbits
    def vertex(kind,w,degree):
        v=len(vertices)
        vertices.append((kind,(w,)*degree))
        return v
    def wire(x,y,w):
        z=vertex('subdivision',w,2)
        edges.extend(((x,(z,0)),(y,(z,1))))
    edges=[]
    for w,ports in locations.items():
        t=len(ports)
        if t==1:
            wire(ports[0],(vertex('cap',w,1),0),w)
        elif t==2:
            wire(*ports,w)
        else:
            nodes=[vertex('copy',w,3) for _ in range(t-2)]
            used=[0]*len(nodes)
            def port(k):
                result=(nodes[k],used[k])
                used[k]+=1
                return result
            for k in range(len(nodes)-1):
                wire(port(k),port(k+1),w)
            leaves=[port(k) for k in range(len(nodes)) for _ in range(3-used[k])]
            assert len(leaves)==t
            for left,right in zip(ports,leaves):
                wire(left,right,w)
    return vertices,edges
