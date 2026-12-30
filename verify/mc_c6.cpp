// Independent Jacobson-Matthews/Cameron-type chain; Bose start; counts by cycle graphs and by block+point.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef long double ld;
struct R{u64 s[4]; static u64 rl(u64 x,int k){return x<<k|x>>(64-k);} 
 R(u64 z){for(auto&x:s){z+=0x9e3779b97f4a7c15ULL;u64 y=z;y=(y^y>>30)*0xbf58476d1ce4e5b9ULL;y=(y^y>>27)*0x94d049bb133111ebULL;x=y^y>>31;}}
 u64 n(){u64 r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return r;}
 int b(int m){return (int)(((unsigned __int128)n()*m)>>64);}};
struct S{int n; vector<array<short,2>> t; vector<char> c; bool imp=false; int X,Y,Z;
 S(int n):n(n),t(n*n),c(n*n,0){}
 void a1(int x,int y,int z){int i=x*n+y; assert(c[i]<2); t[i][c[i]++]=z;}
 void d1(int x,int y,int z){int i=x*n+y; if(t[i][0]==z){t[i][0]=t[i][1];} else assert(c[i]==2&&t[i][1]==z); c[i]--; }
 void add(int x,int y,int z){a1(x,y,z);a1(y,x,z);a1(x,z,y);a1(z,x,y);a1(y,z,x);a1(z,y,x);}
 void del(int x,int y,int z){d1(x,y,z);d1(y,x,z);d1(x,z,y);d1(z,x,y);d1(y,z,x);d1(z,y,x);}
 void step(R&r){int x,y,z,a,b,d;
  if(!imp){do{x=r.b(n);y=r.b(n);z=r.b(n);}while(x==y||y==z||x==z||t[x*n+y][0]==z); a=t[y*n+z][0];b=t[x*n+z][0];d=t[x*n+y][0];
   del(a,y,z);del(x,b,z);del(x,y,d);add(x,y,z);}
  else{x=X;y=Y;z=Z;u64 u=r.n()>>60;a=t[y*n+z][u&1];b=t[x*n+z][u>>1&1];d=t[x*n+y][u>>2&1];
   del(a,y,z);del(x,b,z);del(x,y,d);}
  bool has=false; for(int i=0;i<c[a*n+b];i++) has|=t[a*n+b][i]==d;
  if(has){del(a,b,d);imp=false;add(x,b,d);add(a,y,d);add(a,b,z);}
  else{add(x,b,d);add(a,y,d);add(a,b,z);imp=true;X=a;Y=b;Z=d;}
 }
 void cnt(long&P,long&M,long&C){P=M=C=0; static thread_local vector<short> T; T.resize(n*n); for(int i=0;i<n*n;i++)T[i]=t[i][0];
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){const short*A=&T[a*n],*B=&T[b*n];int cc=A[b];
   long p=0,q=0; for(int x=0;x<n;x++){ if(x==a||x==b||x==cc)continue; int y=B[A[x]]; y=B[A[y]]; p+=(y==x); y=B[A[y]]; q+=(y==x);} P+=p; C+=q;}
  // x in 4-cycle: period 2 of BA, 4 starts; 6-cycle: 6 starts. period dividing 3 excludes 4-cycles.
  assert(P%12==0&&C%6==0); P/=12; C/=6;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){int z=T[x*n+y]; if(z<y)continue; for(int o=0;o<n;o++){if(o==x||o==y||o==z)continue; M+= T[T[o*n+x]*n+T[o*n+y]]==T[o*n+z];}}
  assert(M%2==0); M/=2;}
};
int main(int c,char**v){int n=atoi(v[1]);double secs=atof(v[2]);int thin=atoi(v[3]);u64 seed=atoll(v[4]);
 int W=omp_get_max_threads(); vector<array<ld,10>> res(W);
 #pragma omp parallel
 {int id=omp_get_thread_num();R r(seed*1000003+id*7919+n);S s(n);int m=n/3,h=(m+1)/2;
  auto p=[&](int x,int i){return x+m*(i%3);};
  for(int x=0;x<m;x++){s.add(p(x,0),p(x,1),p(x,2));for(int y=x+1;y<m;y++)for(int i=0;i<3;i++)s.add(p(x,i),p(y,i),p((x+y)*h%m,i+1));}
  for(long i=0;i<400L*n*n;i++)s.step(r); while(s.imp)s.step(r);
  double t0=omp_get_wtime();ld q[10]={0};ld mu=n*(ld)n; ld cP=mu/24,cM=mu/12,cC=mu/12;
  while(omp_get_wtime()-t0<secs){for(int i=0;i<thin;){s.step(r);i+=!s.imp;}long P,M,C;s.cnt(P,M,C);ld a=P-cP,b=M-cM,d=C-cC;
   q[0]+=1;q[1]+=a;q[2]+=b;q[3]+=d;q[4]+=a*a;q[5]+=b*b;q[6]+=d*d;q[7]+=a*b;q[8]+=a*d;q[9]+=b*d;}
  for(int i=0;i<10;i++)res[id][i]=q[i];}
 for(auto&a:res){printf("%d",n);for(auto x:a)printf(" %.12Lg",x);puts("");}
}
