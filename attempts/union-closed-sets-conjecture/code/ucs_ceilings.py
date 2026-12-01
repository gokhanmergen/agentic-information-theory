# Exact one-variable ceilings for single-coordinate entropy methods (homogeneous form).
from mpmath import mp, mpf, log, findroot, diff
mp.dps=30
h=lambda x: -x*log(x)-(1-x)*log(1-x)
L2=log(2)
# C* (Jiang Prop 4.1 / Costa-Sadhu Thm 7.1): root of (1-q)ln(1-q)+q ln(1+q)=0
qs=findroot(lambda q:(1-q)*log(1-q)+q*log(1+q),0.69)
Cstar=mpf(1)/2-(1-qs)*log(1+qs)/(2*L2)
print("q* =",qs); print("C* =",Cstar)
# Envelope ceiling (Claim 3): 1 - max_q (q h(q) + ln2 - h(q^2)) / (2 ln2 - h(q^2))
phi=lambda q:(q*h(q)+L2-h(q*q))/(2*L2-h(q*q))
qe=findroot(lambda q: diff(phi,q),0.698)
print("q_env =",qe," m_env =",phi(qe)); print("C_env =",1-phi(qe))
print("(3-sqrt5)/2 =",(3-mp.sqrt(5))/2)
