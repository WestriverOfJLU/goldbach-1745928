"""Directed integer enclosure for the geometric correction mass J.
This checks only the geometric integral for the explicit new weight, NOT
any analytic prime-distribution theorem or the target Chen lower bound.
Run: python correction.py 32000 upper.
Requires NumPy; all polynomial coefficients and final sums are integers/rationals.
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import numpy as np,sys,time
M=int(sys.argv[1]) if len(sys.argv)>1 else 2000
Q=10**10
upper=(len(sys.argv)<3 or sys.argv[2]=="upper")
assert len(sys.argv)<3 or sys.argv[2] in ("upper","lower")
edges=[F(9,100),F(31,200),F(25,128),F(29,125),F(29,100),F(1)]
lo=[]; seq=[]
for a,b in zip(edges,edges[1:]):
 if upper:
  l=int(a*M); r=min(M-1,-(-b.numerator*M//b.denominator)-1)
 else:
  l=-(-a.numerator*M//a.denominator); r=min(M-1,int(b*M)-1)
 lo.append(l);seq.append(np.array([((Q+i-1)//i if upper else Q//(i+1)) for i in range(l,r+1)],dtype=np.int64))
@lru_cache(None)
def poly(v):
 if not any(v):return 0,np.array([Q],dtype=np.int64)
 j=max(i for i,n in enumerate(v) if n)
 p=list(v);p[j]-=1
 off,a=poly(tuple(p));b=seq[j];off+=lo[j]
 if off>=M:return off,np.array([],dtype=np.int64)
 if not len(a):return off,a
 a=a[:M-off+1];b=b[:M-off+1]
 assert min(int(a.max())*sum(map(int,b)),int(b.max())*sum(map(int,a)))<=2**63-1-Q
 c=np.convolve(a,b)[:M-off+1]
 return off,((c+Q-1)//Q if upper else c//Q)
@lru_cache(None)
def euler(n,j):
 if n==0:return int(j==0)
 if j<0 or j>=n:return 0
 return (j+1)*euler(n-1,j)+(n-j)*euler(n-1,j-1)
def comps(k,n):
 if n==1:yield (k,);return
 for i in range(k+1):
  for c in comps(k-i,n-1):yield (i,)+c
allj=F(0)
for k in range(3,12):
 j=F(0);n=0
 for v in comps(k,5):
  if sum(vv*ll for vv,ll in zip(v,lo))>=M:continue
  r,b,c,d,e=v;D=r+b;S=D+c;T=S+d
  rr=max(r-2,0)
  w=6+(r==0)-4*D-2*(T-D)-(S-D)+r*(r-1)+2*r*(D-r)+r*(S-D)
  w+=b*(b-1)//2
  if w<=0:continue
  off,arr=poly(v)
  val=0
  for l in range(1,k):
   i=M-l-off
   if 0<=i<len(arr): val+=euler(k-1,l-1)*int(arr[i])
  den=7*Q*factorial(k-1)
  for z in v:den*=factorial(z)
  j+=F(M*w*val,den);n+=1
 allj+=j
 print(k,n,float(j),float(allj),flush=True)
print('total',allj,float(allj),'cache',poly.cache_info())

