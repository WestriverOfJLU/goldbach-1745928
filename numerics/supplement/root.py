"""Directed interval arithmetic for branchwise lower-sieve density for S1,S2.
No Li numerical inputs; assumes the indicated marked ordinary sieve estimates.
Run python root.py 4000. Requires NumPy.
"""
import numpy as np,sys
from array import array
from fractions import Fraction as F
from math import ceil,floor
M=int(sys.argv[1]) if len(sys.argv)>1 else 1200
P=10000;Q=10**10;G=10**12;Smax=12*P
Al=array('q',[Q])*(3*P+1);Au=array('q',[Q])*(3*P+1);Bl=array('q',[0])*(2*P+1);Bu=array('q',[0])*(2*P+1)
for i in range(2*P+1,Smax+1):
 j=i-P;Bl.append(Bl[-1]+Al[j]//j);Bu.append(Bu[-1]+(Au[j-1]+j-2)//(j-1))
 if i>3*P:Al.append(Al[-1]+Bl[j-1]//(j-1));Au.append(Au[-1]+(Bu[j]+j-1)//j)
fl=np.zeros(Smax+1,dtype=np.int64);fu=fl.copy();Fl=fl.copy();Fu=fl.copy()
for i in range(P,Smax+1):
 fl[i]=Bl[i]*P//i;fu[i]=(Bu[i]*P+i-1)//i;Fl[i]=Al[i]*P//i;Fu[i]=(Au[i]*P+i-1)//i
# For arguments above 12: f increasing, F decreasing, both converge to same constant.
# Common lower bound f(12) and common upper bound F(12) are enough.
D=M*256*39*107*100;unit=D//M;T0=D*49//100
assert D*P<2**63-1

def v(l,u,hi):
 if hi:return np.minimum(np.minimum((D+u)//2,(32*D-34*l)//39),57*D//64-3*l//2)
 return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),57*D//64-(3*u+1)//2)
def w(x,X,y,Y,z,Z,hi):
 if hi:
  W=np.minimum(np.minimum((66*D-34*z)//107,153*D//256-3*z//8),D-2*y)
  return np.where(2*W>=D+x,W,0)
 W=np.minimum(np.minimum((66*D-34*Z)//107,153*D//256-(3*Z+7)//8),D-2*Y)
 return np.where(2*W>D+X,W,0)
def level1(x,X,hi):return np.maximum(v(x,X,hi),w(x,X,x,X,x,X,hi))
def level2(x,X,y,Y,hi):return np.maximum.reduce(np.broadcast_arrays(level1(x,X,hi),v(y,Y,hi),v(x+y,X+Y,hi),w(x,X,y,Y,y,Y,hi)))
def level3(x,X,y,Y,z,Z,hi):
 V13=v(x+z,X+Z,hi);V23=v(y+z,Y+Z,hi)
 return np.maximum.reduce(np.broadcast_arrays(level2(x,X,y,Y,hi),v(x+y+z,X+Y+Z,hi),w(x,X,y,Y,z,Z,hi),w(x,X,z,Z,y,Y,hi),np.where(V13>=x+2*y+z if hi else V13>X+2*Y+Z,V13,0),np.where(V23>=2*x+y+z if hi else V23>2*X+Y+Z,V23,0)))
def f_lower(n):return fl[np.clip(n,0,Smax)]
def f_upper(n):return np.where(n>Smax,Fu[-1],fu[np.clip(n,0,Smax)])
def F_lower(n):return np.where(n>Smax,fl[-1],Fl[np.clip(n,P,Smax)])
def F_upper(n):return Fu[np.clip(n,P,Smax)]
def ceildiv(a,b):return -(-a//b)
# F decreasing, (s+1)*(-F'(s)) decreasing on s>=1: difference F((B-S)/u-1)-F((A-S)/u-1)
# with A>=B has min at smallest S and u. For f difference min on corners.
start=ceil(F(M,500));maxz=F(31,200);end=floor(M*maxz)
# accumulate gain per largest mark i (only contained cells), reuse across alpha and beta.
g1=np.zeros(end+1,dtype=np.int64);g2=g1.copy();g3=g1.copy()
for i in range(start,end):
 x=i*unit;X=x+unit
 T1lo=level1(x,X,False);T1hi=level1(x,X,True)
 # T0 is constant. Old/new s>=1; use min S=0, u=x for upper improvement.
 diff=max(0,int(F_lower(ceildiv((T0-x)*P,x)))-int(F_upper((T1lo-x)*P//x)))
 g1[i]=4*M*(G//Q)*diff//((i+1)**2)
 if i<start+1:continue
 j=np.arange(start,i,dtype=np.int64);y=j*unit;Y=y+unit
 T2lo=level2(x,X,y,Y,False);T2hi=level2(x,X,y,Y,True)
 # positive lower improvement between T1 and T2; corner minimum.
 diff=np.full_like(y,Q)
 for S in [x,X]:
  for u in [y,Y]:
   lo=(T2lo-S-u)*P//u;hi=ceildiv((T1hi-S-u)*P,u)
   diff=np.minimum(diff,np.maximum(f_lower(lo)-f_upper(hi),0))
 ok=(T2lo>X+3*Y)&(T2lo>T1hi)
 g2[i]=np.sum((4*M*(G//Q)*diff//((i+1)*(j+1)**2))*ok,dtype=np.int64)
 if i<start+2:continue
 j,k=np.tril_indices(i-start,-1);j+=start;k+=start
 y=j*unit;Y=y+unit;z=k*unit;Z=z+unit
 T2lo=level2(x,X,y,Y,False);T2hi=level2(x,X,y,Y,True);T3lo=level3(x,X,y,Y,z,Z,False)
 ok=(T2lo>X+3*Y)&(T3lo>T2hi)
 # Only expand positive lower term, and use full-square supports. For upper F-difference use min S=x+y,u=z.
 lo=(T3lo-x-y-z)*P//z;hi=ceildiv((T2hi-x-y-z)*P,z)
 diff=np.maximum(F_lower(hi)-F_upper(lo),0)*ok
 den=(i+1)*(j+1)*(k+1)**2
 g3[i]=np.sum(4*M*(G//Q)*diff//den,dtype=np.int64)
for name,z in [('S1',F(9,100)),('S2',F(31,200))]:
 e=floor(M*z)
 base=4*F(int(f_lower(int(F(49,100)/z*P))),Q)/z
 gains=[F(int(a[:e].sum(dtype=np.int64)),G) for a in [g1,g2,g3]]
 print(name,'baseline',float(base),'gains',*[float(t) for t in gains],'lower',float(base+sum(gains)),base+sum(gains),flush=True)
