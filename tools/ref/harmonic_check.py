"""Numerical sanity checks for the Prop 5.7 design (pure python, no deps).
1. int_R |s|^xi/(1+s^2) ds = pi/cos(pi*xi/2)   (rpowKernelConst xi)
2. Poisson extension of g(t)=|t|^xi cutoff: |grad P g (iy)| ~ y^(xi-1)
3. Im(-1/z) is harmonic, vanishes on R\\{0}, bounded boundary data, not o(1/|z|): the o(1/|z|) hypothesis is needed
"""
import math
def integ(f, a, b, n=200000):
    h=(b-a)/n; return h*sum(f(a+(i+.5)*h) for i in range(n))
for xi in (0.25,0.5,0.75):
    # substitute s=tan(th): int |tan th|^xi dth over (-pi/2,pi/2)
    v=2*integ(lambda th: math.tan(th)**xi, 0, math.pi/2-1e-9, 400000)
    print("xi",xi,"num",round(v,3),"formula pi/cos(pi xi/2)=",round(math.pi/math.cos(math.pi*xi/2),3))
xi=0.5
g=lambda t: abs(t)**xi*max(0,1-abs(t))
def grad_norm(y):
    # d/dy and d/dx of Poisson integral, at x=0
    Px=lambda x,y: integ(lambda t: g(t)*y/(math.pi*((t-x)**2+y**2)),-1,1,40000)
    e=1e-4*y
    return math.hypot((Px(e,y)-Px(-e,y))/(2*e),(Px(0,y+e)-Px(0,y-e))/(2*e))
for y in (0.1,0.01,0.001):
    print("y",y,"|grad|*y^(1-xi)=",round(grad_norm(y)*y**(1-xi),3))
for r in (0.1,0.01,0.001):
    z=complex(0,r)  # Im(-1/z) at z = i r equals 1/r : S*|z| = 1, not -> 0
    print("Im(-1/z) at ir:",(-1/z).imag,"times |z| =",abs(z)*(-1/z).imag)
