"""Directed ordinary-sieve component integrals. No Wu double-sieve increments."""
from fractions import Fraction as F
from array import array
from math import ceil,floor
import numpy as np,sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 32000
P=20000;Q=10**12;G=10**15;Smax=12*P
# enclosure for A(s)=s Fbar(s), B(s)=s fbar(s). Each trapezoid integration error <=1/(4P^3).
Al=[Q]*(3*P+1);Au=Al.copy();Bl=[0]*(2*P+1);Bu=Bl.copy();err=-(-Q//(4*P**3))
def step(l,u,j):
 den=2*j*(j-1);lo=l[j-1]*j+l[j]*(j-1);hi=u[j-1]*j+u[j]*(j-1)
 return max(0,lo//den-err),-(-hi//den)+err
for i in range(2*P+1,Smax+1):
 j=i-P;lo,hi=step(Al,Au,j);Bl.append(Bl[-1]+lo);Bu.append(Bu[-1]+hi)
 if i>3*P:
  lo,hi=step(Bl,Bu,j);Al.append(Al[-1]+lo);Au.append(Au[-1]+hi)
fl=np.zeros(Smax+1,dtype=np.int64);fu=fl.copy();Fl=fl.copy();Fu=fl.copy()
for i in range(P,Smax+1):
 fl[i]=Bl[i]*P//i;fu[i]=-(-Bu[i]*P//i);Fl[i]=Al[i]*P//i;Fu[i]=-(-Au[i]*P//i)
# exact rational exponent grid
alpha=F(9,100);beta=F(31,200);d0=F(25,128);sigma=F(29,125);tau=F(29,100)
D=M*256*39*107*1000;unit=D//M;A0=int(D*alpha)
assert D*P<2**63-1 and 400*(G//Q)*Q<2**63-1

def v(l,u):return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),57*D//64-(3*u+1)//2)
def lower_T_pair(a,A,b,B):
 T=v(a,A)
 if A<=int(d0*D):
  def w(Y,Z):
   W=np.minimum(np.minimum((66*D-34*Z)//107,153*D//256-(3*Z+7)//8),D-2*Y)
   return np.where(2*W>D+A,W,0)
  T=np.maximum.reduce(np.broadcast_arrays(T,v(b,B),v(a+b,A+B),w(B,A0),w(A0,B)))
 return np.maximum(T,D//2)
# 4/alpha=400/9. Separate sum over interval, conservative outside/inside coverage.
for name,lo,hi in [('S3',alpha,d0),('S4',d0,F(1,4)),('S5',F(1,4),F(57,224)),('S6',F(57,224),tau),('S7',d0,sigma)]:
 i=np.arange(floor(lo*M),ceil(hi*M),dtype=np.int64);a=i*unit;A=a+unit
 T=np.maximum(v(a,A),D//2);T=np.where(T>2*A,T,D//2)
 s=(T-A)*P//A0;assert min(s)>=P
 direct=Fu[np.minimum(s,Smax)]
 # exact width of intersection, integrate using worst lower t endpoint
 wid=np.minimum(A,ceil(hi*D))-np.maximum(a,floor(lo*D));assert min(wid)>=0
 # Python integer arithmetic at boundaries; all whole cells use vectorized integer arithmetic
 den=9*i;n=400*(G//Q)*direct
 totals=(n+den-1)//den
 for j in [0,len(i)-1]:
  totals[j]=-(-int(n[j])*int(wid[j])//(int(den[j])*unit))
 endpoint=F(int(totals.sum()),G);print(name,endpoint,float(endpoint),flush=True)
for name,lo,hi,lo2,hi2,ordered in [('S8',alpha,beta,alpha,beta,True),('S9',beta,d0,alpha,beta,False),('S10',d0,sigma,alpha,beta,False),('SBB',beta,d0,beta,d0,True)]:
 j=np.arange(ceil(lo2*M),floor(hi2*M),dtype=np.int64);b=j*unit;B=b+unit
 total=0
 for i in range(ceil(lo*M),floor(hi*M)):
  a=i*unit;A=a+unit;T=lower_T_pair(a,A,b,B);T=np.where((T>2*A)&(T>A+2*B),T,D//2)
  ss=(T-A-B)*P//A0;direct=fl[np.clip(ss,0,Smax)];den=9*(i+1)*(j+1)
  num=400*(G//Q)*direct
  if ordered:
   mask=B<=a;total+=int(np.sum((num//den)*mask,dtype=np.int64))
   # equal-bin ordered triangle (half the rectangle). No distinct-prime diagonal mass.
   if j[0]<=i<=j[-1]:
    k=i-int(j[0]);total+=int(num[k]//(2*den[k]))
  else:total+=int(np.sum(num//den,dtype=np.int64))
 endpoint=F(total,G);print(name,endpoint,float(endpoint),flush=True)
