"""Reproduce numeric controls from Environment-as-the-Forge v0.1 (Python 3, NumPy)."""
import numpy as np
from math import exp, log, pi
from itertools import product

K=np.array([[0,1,-1j],[1,0,1],[1j,1,0]],complex)
for d, want in [([1,2,3],1/12),([1,1,1],1/4)]:
    G=np.diag(d)
    H=-G-1j*K
    R=np.linalg.inv(G+1j*K)
    Rrev=np.linalg.inv(G+1j*K.T)
    e_minus=np.linalg.norm(H@H.conj().T-H.conj().T@H)**2/8
    e_plus=np.linalg.norm(H@H-H.conj().T@H.conj().T)**2/8
    contrast=abs(R[1,0])**2-abs(R[0,1])**2
    assert np.allclose(Rrev,R.T)
    assert np.isclose(contrast,want)
    assert np.isclose(e_minus,sum((d[i]-d[j])**2 for i,j in [(0,1),(0,2),(1,2)]))
    assert np.isclose(e_plus,sum((d[i]+d[j])**2 for i,j in [(0,1),(0,2),(1,2)]))
    print("loop",d,"books",e_minus,e_plus,"contrast",contrast)
r=.28**(1/.9)
delta=.05*(.28*r**2.1/2.1-r**3/3)
w=.02+delta
alpha=.15; beta=.15+.16*w
t=log(beta/alpha)/(beta-alpha)
peak=(exp(-alpha*t)-exp(-beta*t))/2
assert abs(peak-.0039024087155018206)<1e-14
# Independent midpoint time-discretization of both projected pulse orders.
N=200000
ramp=1-np.abs(2*(np.arange(N)+.5)/N-1)
def write(seq):
    w0=.01
    for sign in seq:
        for dr in (sign*ramp**2-.28*ramp**1.1)*(.1/N):
            w0=min(1,max(0,w0+dr))
    return w0
assert abs(write([1,-1]))<1e-12
assert abs(write([-1,1])-w)<1e-9
print("write endpoints",0,w,"peak",peak,"time",t)
a,b,delta=42.33256,68.8,1.00941*13.605693122994
assert abs((a+delta)+(b-delta)-(a+b))<1e-12
ratios=[(bb-delta)/(aa+delta) for aa,bb in product([a-.0001,a+.0001],[b-.5,b+.5])]
assert max(ratios)<1
print("lead",b/a,(b-delta)/(a+delta),"total",a+b,"corner max",max(ratios))
AU=149597870700; R_s=695700000; GM=1.32712440018e20; sigma=5.670374419e-8
for r in (AU,30*R_s,10*R_s):
    F=1361*(AU/r)**2
    print("solar",r/R_s,F,(F/(4*sigma))**.25,(F/sigma)**.25,2*GM/r**3)
for n in [1e8,1e9]:
    print("particle",n*3e5,.5*n*1.67262192369e-27*(3e5)**3)
for B in [1e-8,1e-7]:
    print("MHD perpendicular",3e5*B**2/(4*pi*1e-7))
print("PASS: analytic model controls and independent pulse discretization; no laboratory data.")
