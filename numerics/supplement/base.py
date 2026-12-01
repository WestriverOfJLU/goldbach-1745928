"""Upper enclosure of a three-prefix causal policy using Lichtman (6.4).
This is an independent policy, not a replay of Chan's saved table. Only the
numerical integral is evaluated. All endpoints are directed integers.
"""
from fractions import Fraction as F
from array import array
import numpy as np,sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 1200
P=10000; Q=10**14; G=10**14; Smax=12*P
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
# integer scale for v and w, use 1/M cells. Avoid overflow.
D=M*256*39*107*500; unit=D//M; A=299*D//500; mu=25*D//128; rho=F(19,96)
assert D*P<2**63//4

def v(l,u):return np.minimum(np.minimum((D+l)//2,(32*D-34*u)//39),57*D//64-(3*u+1)//2)
def lev(x,y,z,X,Y,Z):
 def w(Y,Z):
  W=np.minimum(np.minimum((66*D-34*Z)//107,153*D//256-(3*Z+7)//8),D-2*Y)
  return np.where(2*W>D+X,W,0)
 V13=v(x+z,X+Z);V23=v(y+z,Y+Z)
 T=np.maximum.reduce(np.broadcast_arrays(v(x,X),v(y,Y),v(x+y,X+Y),v(x+y+z,X+Y+Z),w(Y,Z),w(Z,Y),np.where(V13>X+2*Y+Z,V13,0),np.where(V23>2*X+Y+Z,V23,0)))
 return np.where(X<=mu,T,v(x,X))
# initial fixed level Fbar(Theta/rho)*4/rho
si=F(299,500)/rho
assert 3<si<4
# (s Fbar(s))' = fbar(s-1) <= (s-3)/2 on 3<=s<=4.
init=4/F(299,500)*(1+(si-3)**2/4)
assert sum(F(3)**j/__import__("math").factorial(j) for j in range(9))>rho/F(1,100)
# compact z>=1/100, include crossing cells (full rectangular upper bound).
start=M//100; end=ceildiv(19*M,96)
j,k=np.tril_indices(end-start);j+=start;k+=start
S=0
for i in range(start,end):
 mask=j<=i;jj=j[mask];kk=k[mask]
 x=i*unit;y=jj*unit;z=kk*unit;X=x+unit;Y=y+unit;Z=z+unit
 B=lev(x,y,z,X,Y,Z)
 # A>=B. f(Aarg)-f(Barg) increases in S and u as long as Barg>2,
 # and decreases in each when Barg<2. At mixed cells a bound is f(Aarg)
 # at the smallest u allowing Barg=2, or simple absolute f(Aarg) at corner.
 # Better universal bound: max over both-positive corner and kink maximum,
 # kink can occur only if B-S between 3z and 3Z for S in [x+y,X+Y].
 smin=X+Y;smax=x+y
 # all above: max at large S and large u. all below: max at small S and small u.
 hi1=ceildiv((A-smin-Z)*P,Z);lo1=(B-smin-Z)*P//Z
 hi2=ceildiv((A-smax-z)*P,z);lo2=(B-smax-z)*P//z
 diff1=np.maximum(fhi(hi1)-flo(lo1),0);diff2=np.maximum(fhi(hi2)-flo(lo2),0)
 allabove=B-smin>=3*Z;allbelow=B-smax<=3*z
 # crossing: bound maximum by evaluating kink at u>=max(z,(B-smin)/3).
 # also corners to cover regions where kink outside due to rectangle endpoints.
 umin=np.maximum(3*z,B-smin) # 3*u
 kink=2*P+ceildiv(3*(A-B)*P,umin)
 diff=np.where(allabove,diff1,np.where(allbelow,diff2,np.maximum.reduce([diff1,diff2,fhi(kink)])))
 # use exact ordering volume: i=j=k => /6; one equality => /2; else 1.
 symmetry=np.where((i==jj)&(jj==kk),6,np.where((i==jj)|(jj==kk),2,1))
 den=i*jj*kk**2*symmetry
 val=ceildiv(4*M*(G//Q)*diff,den)
 assert np.all(val>=0)
 S+=int(val.sum(dtype=np.int64))
# tail use D(10) enclosure; log rho/.01 < 3, all constants rational.
D10=F(int(Fu[10*P]-fl[10*P]),Q);h=F(1,100)
# D(s) <= 100D10/s^2 and ordered x,y integration <= .5 log^2(rho/z)
tail=200*D10*h/(rho-h)**2*(9+6+2)
total=init+F(S,G)+tail
print('M',M,'initial',init,float(init),'compact',F(S,G),S/G,'tail',tail,float(tail),'total',total,float(total),flush=True)
assert total>0
