import sys,statistics as st,math
from collections import defaultdict
runs=defaultdict(list)
for f in sys.argv[1:]:
 for line in open(f):
    n,i,seed,steps,burn,thin,k,p,pp,m,mm,pm=map(int,line.split())
    runs[n].append((i,k,p/k,pp/k,m/k,mm/k,pm/k,steps))
for n in sorted(runs):
 rows=runs[n];N=sum(r[1] for r in rows);assert len(set(r[0] for r in rows))==len(rows)
 print(n,len(rows),N,sum(r[-1] for r in rows))
 def mean(j):return sum(r[1]*r[j] for r in rows)/N
 for j,aut,linear in [(2,24,1),(4,12,1)]:
    mu=mean(j);var=(mean(j+1)-mu**2)*N/(N-1)
    def err(g):return (sum((r[1]*g(r))**2 for r in rows)*len(rows)/(len(rows)-1))**.5/N
    se=err(lambda r:r[j]-mu)
    vse=err(lambda r:r[j+1]-2*mu*r[j]+mu**2-var)
    pred=(n*n+linear*n)/aut
    print('PM'[j//2-1],*[round(x,7) for x in (mu,se,var,vse,pred,(mu-pred)/se, (aut*mu-n*n)/n,(aut*var-n*n)/n)])
 print('cov',mean(6)-mean(2)*mean(4))
