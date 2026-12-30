#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
using u64=uint64_t;
// One state per chain. d contains a third point for every off-diagonal
// pair. Only the three pairs of a negative triple (x,y,z) have a second
// valid entry in e. x < 0 flags a proper system.
struct Chain {
 int n; u64 state;
 unsigned rand32(){u64 s=(state+=0x9e3779b97f4a7c15ULL);s=(s^(s>>30))*0xbf58476d1ce4e5b9ULL;s=(s^(s>>27))*0x94d049bb133111ebULL;return (s^(s>>31))>>32;}
 int vertex(){u64 p=u64(rand32())*n;while(uint32_t(p)<(-uint32_t(n))%n)p=u64(rand32())*n;return p>>32;}
 int d[64][64],e[64][64],x=-1,y,z;
 bool used[64]={};
 void put(int i,int j,int a){d[i][j]=d[j][i]=a;}
 void extra(int i,int j,int a){e[i][j]=e[j][i]=a;}
 // Partition cyclic differences into base blocks, then develop by translation.
 bool init(int a){
   int m=n/2;while(a<=m&&used[a])a++;
   if(a>m)return true;
   used[a]=true;
   for(int b=a+1;b<=m;b++)if(!used[b]){
     int c=min(a+b,n-a-b);if(c<=b||used[c])continue;
     used[b]=used[c]=true;
     if(init(a+1)){
       for(int i=0;i<n;i++){int j=(i+a)%n,k=(j+b)%n;put(i,j,k);put(i,k,j);put(j,k,i);}return true;
     }
     used[b]=used[c]=false;
   }
   used[a]=false;return false;
 }
 void check(){
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
      int k=d[i][j];if(k==i||k==j||k<0||k>=n||d[j][i]!=k||d[i][k]!=j)abort();
   }
 }
 void step(){
   int a,b,c;
   if(x<0){
     do{x=vertex();y=vertex();z=vertex();}while(x==y||y==z||x==z||d[x][y]==z);
     a=d[y][z];b=d[x][z];c=d[x][y];
     put(y,z,x);put(x,z,y);put(x,y,z);
   }else{
     unsigned r=rand32();
     a=r&1?e[y][z]:d[y][z]; b=r&2?e[x][z]:d[x][z]; c=r&4?e[x][y]:d[x][y];
     if(a==b||a==c||b==c||d[a][b]==z||d[a][c]==y||d[b][c]==x)return;
     if(!(r&1))put(y,z,e[y][z]);
     if(!(r&2))put(x,z,e[x][z]);
     if(!(r&4))put(x,y,e[x][y]);
   }
   // The first three old blocks have been removed; update the six
   // cross pairs. The last three pairs either close or carry a defect.
   put(x,b,c);put(x,c,b);put(y,a,c);put(y,c,a);put(z,a,b);put(z,b,a);
   if(d[a][b]==c){put(a,b,z);put(a,c,y);put(b,c,x);x=-1;}
   else{extra(a,b,z);extra(a,c,y);extra(b,c,x);x=a;y=b;z=c;}
 }
 // Cross-pair tests on the link matching at each possible center.
 pair<int,int> counts(){
   int p=0,m=0;
   for(int t=0;t<n;t++){
     int l[32],h[32],s=0;auto f=d[t];
     for(int i=0;i<n;i++)if(i<f[i]){l[s]=i;h[s++]=f[i];}
     for(int i=0;i<s;i++){
       auto g=d[l[i]],q=d[h[i]];
       for(int j=0;j<i;j++){
         int a=g[l[j]],b=q[h[j]],c=g[h[j]],r=q[l[j]];
         p+=(a==b)+(c==r);m+=(f[a]==b)+(f[c]==r);
       }
     }
   }
   if(p%6||m%3)abort();
   return {p/6,m/3};
 }
 void run(int id,int size,int visits,int thin,u64 seed){
   n=size;state=seed;memset(d,-1,sizeof d);if(!init(1))abort();check();
   int burn=100000,seen=0,k=0;long long steps=0,P=0,M=0,PP=0,MM=0,PM=0;
   while(k<visits){
     step();steps++;
     if(x<0&&steps>burn&&++seen%thin==0){
       if(k%4096==0)check();auto [p,m]=counts();
       P+=p;M+=m;PP+=p*p;MM+=m*m;PM+=p*m;k++;
     }
   }
   #pragma omp critical
   {cout<<n<<" "<<id<<" "<<seed<<" "<<steps<<" "<<burn<<" "<<thin<<" "<<visits<<" "<<P<<" "<<PP<<" "<<M<<" "<<MM<<" "<<PM<<endl;}
 }
};
int main(int argc,char **argv){
 if(argc!=7){cerr<<"Expected repeats offset samples19 samples31 samples43 samples61\n";return 2;}
 int repeats=atoi(argv[1]),offset=atoi(argv[2]);
 #pragma omp parallel for schedule(dynamic)
 for(int i=0;i<4*repeats;i++){
   int j=i%4,id=offset+i/4;int sizes[]={19,31,43,61},thins[]={4,6,8,11};
   Chain c;c.run(id,sizes[j],atoi(argv[3+j]),thins[j],uint64_t(id*4+j+1)*0x10000000001ULL+6329);
 }
 return 0;
}
