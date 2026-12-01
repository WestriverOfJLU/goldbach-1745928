"""Lower enclosure of the fourth-mark gain G4.
Selected boxes satisfy the strict cap and complementary square tests.
Run python four_endpoint.py 1000. Requires NumPy.
"""
from fractions import Fraction as F
from array import array
import numpy as np,sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 800
P=10000; Q=10**12; G=10**12; Smax=12*P
Al=array('q',[Q])*(3*P+1);Au=array('q',[Q])*(3*P+1);Bl=array('q',[0])*(2*P+1);Bu=array('q',[0])*(2*P+1)
# On every unit branch |fbar''|,|Fbar''|<=3, from the differential-delay
# equations and |fbar'|,|Fbar'|<=1. Trapezoid error <=1/(4P^3).
err=(Q+4*P**3-1)//(4*P**3)
def step(lo,hi,j):
 den=2*j*(j-1)
 l=(lo[j-1]*j+lo[j]*(j-1))//den-err
 u=-(-(hi[j-1]*j+hi[j]*(j-1))//den)+err
 return max(0,l),u
for i in range(2*P+1,Smax+1):
 j=i-P; l,u=step(Al,Au,j);Bl.append(Bl[-1]+l);Bu.append(Bu[-1]+u)
 if i>3*P:
  l,u=step(Bl,Bu,j);Al.append(Al[-1]+l);Au.append(Au[-1]+u)
fl=np.zeros(Smax+1,dtype=np.int64);fu=fl.copy();Fl=fl.copy();Fu=fl.copy()
for i in range(P,Smax+1):
 fl[i]=Bl[i]*P//i;fu[i]=(Bu[i]*P+i-1)//i;Fl[i]=Al[i]*P//i;Fu[i]=(Au[i]*P+i-1)//i
# arrays on 0..12. For beyond 12 use the common bounds by monotonicity.
def flo(n):return fl[np.clip(n,0,Smax)]
def fhi(n):return np.where(n>Smax,Fu[-1],fu[np.clip(n,0,Smax)])
def ceildiv(a,b):return -(-a//b)

from itertools import combinations
D=256*39*107*M
G=10**12
unit=D//M
# Inputs are arrays of exponents multiplied by D.
def v(l,u,hi):
 if hi:
  return np.minimum(np.minimum((D+u)//2,(32*D-34*l)//39),(57*D)//64-3*l//2)
 return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),(57*D)//64-3*u//2)
def level(l,u,hi):
 x,y,z=l; x1,y1,z1=u
 v1=v(x,x1,hi);v2=v(y,y1,hi);v12=v(x+y,x1+y1,hi);v123=v(x+y+z,x1+y1+z1,hi)
 v13=v(x+z,x1+z1,hi);v23=v(y+z,y1+z1,hi)
 a,b,c=l if hi else u
 v13=np.where(v13>a+2*b+c,v13,0) if not hi else np.where(v13>=a+2*b+c,v13,0)
 v23=np.where(v23>2*a+b+c,v23,0) if not hi else np.where(v23>=2*a+b+c,v23,0)
 def w(y,z):
  W=np.minimum(np.minimum((66*D-34*z)//107,153*D//256-3*z//8),D-2*y)
  return np.where(W>(D+(x if hi else x1))//2,W,0) if not hi else np.where(W>=(D+x)//2,W,0)
 return np.maximum.reduce(np.broadcast_arrays(v1,v2,v12,v123,v13,v23,w(b,c),w(c,b)))
start=(M+499)//500
end=(25*M)//128
inds=np.array(list(combinations(range(start,end),3)),dtype=np.int64)[:,::-1]
Gsum=0; count=0; nall=0
for i in range(start+3,end):
 j=inds[inds[:,0]<i]
 if not len(j):continue
 idx=np.vstack([np.full(len(j),i),j.T]);l=idx*unit;u=l+unit
 tlo=level(l[:3],u[:3],False);thi=level(l[:3],u[:3],True)
 mask=tlo>u[0]+u[1]+3*u[2]
 idx=idx[:,mask];l=l[:,mask];u=u[:,mask];thi=thi[mask]
 if not len(thi):continue
 new=np.zeros_like(thi)
 for bit in range(8,16):
  I=[j for j in range(4) if (bit>>j)&1];Ic=[j for j in range(4) if not ((bit>>j)&1)]
  Bl=l[I].sum(axis=0);Bu=u[I].sum(axis=0);T=v(Bl,Bu,False)
  ok=(T>thi)
  for j in Ic:
   C=Bu+2*u[j]
   for k in Ic:
    if k<j:C=C+u[k]
   ok &= T>C
  new=np.maximum(new,np.where(ok,T,0))
 mask=new>thi
 nall+=int(mask.sum())
 idx=idx[:,mask];l=l[:,mask];new=new[mask];thi=thi[mask]
 if not len(new):continue
 Slo=l.sum(axis=0);R0=thi-Slo;R1=new-Slo
 assert np.all((R0>0)&(R1>R0))

 # for a fixed old/new cap, difference of F is increasing in S and u.
 # both arguments are >=1 on the retained third-cube region.
 so=l.sum(axis=0);u0=l[3]
 a=ceildiv((thi-so)*P,u0); b=(new-so)*P//u0
 assert np.all(a>=P) and np.all(b>=P)
 low=np.where(a>Smax,fl[-1],Fl[np.clip(a,0,Smax)])
 high=Fu[np.clip(b,0,Smax)]
 diff=np.maximum(low-high,0)
 den=np.prod(idx+1,axis=0)*(idx[3]+1)
 val=4*M*diff//den
 assert np.all(val>=0)
 Gsum+=int(val.sum(dtype=np.int64));count+=int(np.count_nonzero(val))
print('mesh',M,'eligible',nall,'nonzero',count,'gain',F(Gsum,G),Gsum/G)
