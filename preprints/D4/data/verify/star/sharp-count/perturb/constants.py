"""Rational constants in the pairing to Procrustes implication."""
from fractions import Fraction as Q
from math import comb
import runpy
from pathlib import Path
from flint import fmpq_poly
def need(x,why):
    if not x:raise ValueError(why)
def check(sigma=Q('0.0001'),M=Q('0.005')):
    need(type(sigma) is Q and type(M) is Q and 0<sigma and 0<M,'inputs')
    cap=Q(1,2)+sigma/4
    b=(4*cap-1)/3
    # Legendre series recovered by elimination on coefficients.
    t=fmpq_poly([0,1])
    P=[t**0,t]
    f=(t-b.numerator*P[0]/b.denominator)*(t+1)*(t+3*P[0]/5)**2
    for k in range(2,5):P.append(((2*k-1)*t*P[-1]-(k-1)*P[-2])/k)
    r=f;Cs=[]
    for k in range(4,-1,-1):
        y=r[k]/P[k][k]
        need(y>0,'Legendre sign');Cs.append(y);r-=y*P[k]
    need(r==0 and f(1)<10*Cs[-1],'neighbors')
    print('neighbor cap',b,'Legendre',Cs[::-1],'ratio',f(1)/Cs[-1])
    need(comb(22,2)==231 and comb(24,3)==22*92 and comb(24,2)==23*12,'multiplicities')
    need(2*Q('0.99')**2-1>cap and Q('0.997')**2<1-M,'pair separation')
    need(Q('0.501')*Q('1.997')>1,'shrink')
    need(Q('0.2505')*M+M/2+sigma/4<Q('0.004')*Q('0.997'),'coherence')
    need(4*Q('0.504')**2-1<Q('0.017'),'single error')
    L=Q('4.016')*(Q('0.2505')*11*M+3*M+11*sigma/8)/Q('0.997')
    need(L<Q('0.117') and L*Q('0.017')<Q('0.002'),'sum error')
    B=Q('0.119')
    need(4*B<Q('1.5') and 6*B<(1-Q('0.117'))**2,'degree rounding')
    need(4*(B+Q('0.002'))<Q('0.7')**2 and Q('3.29')**2<12,'graph')
    need(2*B/6<Q('0.04') and Q('0.894')**2<Q('0.8'),'first basis')
    need(Q('0.04')<Q('0.0112')*(1+Q('0.894'))**2 and B<Q('0.35')**2,'polar')
    need(Q('1.414')**2<2 and B+Q('0.002')<Q('0.0104')*(2+Q('1.414'))**2,'signs')
    need(Q('2.70')*Q('0.0112') < Q('0.174')**2 and Q('0.0104')<Q('0.102')**2,'errors')
    need(Q('0.0112')+Q('0.276')**2<Q('0.088'),'lines')
    need(Q('2.01')*M+2*Q('0.088')<Q('0.187')<Q('0.44')**2 and 2*Q('0.187')<2-2*cap,'labelling')
    S=Q('0.012158')
    need(sigma<=S,'tangent')
    for d in (Q('0.008554'),Q('0.460617')):
        y=d*d
        need(-1819*y*y+(400-1146*S)*y-191*S*S>0,'tangent endpoints')
    need(Q('2.45')**2>6 and (Q('4.90')+Q('0.008554'))**2*Q('0.008554')**2/2<Q('0.0009')<Q(3,350),'Gram')
    print('VERIFIED constants. L <=',L,'d^2 < 187/1000, S_I < 9/10000')
if __name__=='__main__':
    check()
    for v in [Q('0.01'),0.01]:
        try:check(M=v)
        except ValueError:pass
        else:raise RuntimeError('bad input passed')
    old=Path(__file__).resolve().parents[2]/'marchal-cells/m2/theory-breakthroughs/scripts'
    need(__debug__,'enable asserts')
    runpy.run_path(str(old/'17_tangent_certificate.py'))['check']()
    runpy.run_path(str(old/'29_covering_moments.py'))['radial_bounds']()
