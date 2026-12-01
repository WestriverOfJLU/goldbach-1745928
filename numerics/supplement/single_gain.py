from fractions import Fraction as F
import numpy as np
from array import array
from math import ceil,floor
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 10000
D=256*39*107*1000*M;G=10**15;unit=D//M
alpha=F(9,100);d0=F(25,128);h=F(1,500)
P=10000;Q=10**10
Al=array('q',[Q])*(3*P+1);Au=array('q',[Q])*(3*P+1);Bl=array('q',[0])*(2*P+1);Bu=array('q',[0])*(2*P+1)
for i in range(2*P+1,8*P+1):
 j=i-P;Bl.append(Bl[-1]+Al[j]//j);Bu.append(Bu[-1]+(Au[j-1]+j-2)//(j-1))
 if i>3*P:Al.append(Al[-1]+Bl[j-1]//(j-1));Au.append(Au[-1]+(Bu[j]+j-1)//j)
# Lower bound s^2 fbar'(s)=s Fbar(s-1)-s fbar(s); nonincreasing s>=2.
segments=[]
for j in range(8,32):
 s=F(j+1,4);i=int(s*P);q=F(i*Al[i-P],i-P)-Bu[i];c=max(0,q//10000) # scale 10^6
 if c>0:segments.append((j,j+1,int(c)))
print('deriv segments',segments,flush=True)
def v(l,u,hi):
 if hi:return np.minimum(np.minimum((D+u)//2,(32*D-34*l)//39),57*D//64-3*l//2)
 return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),57*D//64-(3*u+1)//2)
# t1<=d0; t3<=t2, w evaluated at t3=t2 (monotone). Independent of residual third prime.
j=np.arange(ceil(M*h),floor(M*alpha),dtype=np.int64);b=j*unit;B=b+unit
Gsum=0;count=0
for i in range(ceil(M*alpha),floor(M*d0)):
 a=i*unit;A=a+unit;T0lo=v(a,A,False);T0hi=v(a,A,True)
 W=np.minimum(np.minimum((66*D-34*B)//107,153*D//256-(3*B+7)//8),D-2*B);W=np.where(2*W>D+A,W,0)
 T=np.maximum.reduce(np.broadcast_arrays(v(a,A,False),v(b,B,False),v(a+b,A+B,False),W))
 ok=(T>T0hi)&(T0lo>A+3*int(alpha*D))
 if not np.any(ok):continue
 bl=b[ok];R0=T0hi-a-bl;R1=T[ok]-a-bl;den0=(i+1)*(j[ok]+1)
 for low,hi,c in segments:
  L=np.maximum(R0,-(-low*bl//4));U=np.minimum(R1,hi*bl//4);m=U>L;count+=int(m.sum())
  # dt1 dt2 / (t1*t2) >= 1 / ((i+1)*(j+1)); gain =4 int Qf((T-t1-t2)/t2) dT/(T-t1-t2)^2
  for aa,bb,cc in zip(L[m].tolist(),U[m].tolist(),den0[m].tolist()):Gsum+=(4*D*G*c*(bb-aa))//(10**6*cc*aa*bb)
print('S3 gain lower',F(Gsum,G),Gsum/G,'segments',count)
