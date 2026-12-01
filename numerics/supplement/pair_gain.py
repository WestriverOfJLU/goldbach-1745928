from fractions import Fraction as F
import numpy as np
from math import ceil,floor
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 2000
D=256*39*107*1000*M;G=10**15;unit=D//M
alpha=F(9,100);beta=F(31,200);d0=F(25,128);h=F(1,500)
# exact safe enclosure of level functions

def v(l,u,hi):
 if hi:return np.minimum(np.minimum((D+u)//2,(32*D-34*l)//39),57*D//64-3*l//2)
 return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),57*D//64-(3*u+1)//2)
def levels(l,u,hi):
 x,y,z=l;x1,y1,z1=u
 v1=v(x,x1,hi);v2=v(y,y1,hi);v12=v(x+y,x1+y1,hi);v123=v(x+y+z,x1+y1+z1,hi)
 v13=v(x+z,x1+z1,hi);v23=v(y+z,y1+z1,hi)
 a,b,c=l if hi else u
 v13=np.where(v13>=a+2*b+c,v13,0) if hi else np.where(v13>a+2*b+c,v13,0)
 v23=np.where(v23>=2*a+b+c,v23,0) if hi else np.where(v23>2*a+b+c,v23,0)
 def w(Y,Z):
  W=np.minimum(np.minimum((66*D-34*Z)//107,153*D//256-3*Z//8 if hi else 153*D//256-(3*Z+7)//8),D-2*Y)
  return np.where(W>=(D+x)//2,W,0) if hi else np.where(2*W>D+x1,W,0)
 return np.maximum.reduce(np.broadcast_arrays(v1,v2,v12,v123,v13,v23,w(b,c),w(c,b)))
def base(l,u,hi):
 a,b=l;A,B=u
 z=int(D*alpha)
 def w(Y,Z):
  W=np.minimum(np.minimum((66*D-34*Z)//107,153*D//256-3*Z//8 if hi else 153*D//256-(3*Z+7)//8),D-2*Y)
  return np.where(W>=(D+a)//2,W,0) if hi else np.where(2*W>D+A,W,0)
 Y=b if hi else B
 return np.maximum.reduce(np.broadcast_arrays(v(a,A,hi),v(b,B,hi),v(a+b,A+B,hi),w(Y,z),w(z,Y)))
# lower bound for integral of derivative from Tbase to Tnew; Q(s) bounds as prior cert
segments=[(0,1,3,1,1,1),(3,1,13,4,23,36),(13,4,7,2,3,10),(7,2,15,4,2,11),(15,4,4,1,1,15)]
for label,lo,high in [('S8',alpha,beta),('S9',beta,d0),('SBB',beta,d0)]:
 j,k=np.meshgrid(np.arange(ceil(M*(beta if label=='SBB' else alpha)),floor(M*(d0 if label=='SBB' else beta))),np.arange(ceil(M*h),floor(M*alpha)),indexing='ij');j=j.ravel();k=k.ravel()
 total=0;count=0
 for i in range(ceil(M*lo),floor(M*high)):
  mask=(j<i) if label in ('S8','SBB') else np.ones_like(j,dtype=bool)
  if not mask.any():continue
  inds=np.vstack([np.full(mask.sum(),i),j[mask],k[mask]]);l=inds*unit;u=l+unit
  Tl=base(l[:2],u[:2],False);Th=base(l[:2],u[:2],True);Tnew=levels(l,u,False)
  ok=(Tl>u[0]+u[1]+2*int(alpha*D))&(Tnew>Th)
  if not np.any(ok):continue
  inds=inds[:,ok];l=l[:,ok];Th=Th[ok];Tnew=Tnew[ok]
  Slo=l.sum(axis=0);R0=Th-Slo;R1=Tnew-Slo
  assert np.all(R0>0)
  den0=np.prod(inds+1,axis=0)
  for ln,ld,hn,hd,cn,cd in segments:
   A=np.maximum(R0,-(-ln*l[2]//ld));B=np.minimum(R1,hn*l[2]//hd)
   m=B>A;count+=int(m.sum())
   for aa,bb,cc in zip(A[m].tolist(),B[m].tolist(),den0[m].tolist()):total+=(4*D*G*cn*(bb-aa))//(cd*cc*aa*bb)
 print(label,'gain lower',F(total,G),total/G,'segments',count,flush=True)
