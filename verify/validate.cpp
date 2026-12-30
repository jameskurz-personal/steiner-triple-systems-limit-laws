// Independent recount on random visited states.
// Supply a temporary name for the sampler entry point.
#define main switch_main
#include "switch.cpp"
#undef main
int main(){
 for(int n:{19,31,43,61}){
   Chain c;c.n=n;c.state=883393+n;memset(c.d,-1,sizeof c.d);
   assert(c.init(1));int seen=0;
   for(int step=0;seen<100;step++){
     c.step();if(c.x>=0||step<2000)continue;
     c.check();auto [p,m]=c.counts();int pc=0,mc=0;
     // For each block and external point reflect its vertices through the
     // point's matching. An image block is the opposite base of a mitre.
     // Fixing one block vertex while reflecting the others tests a Pasch.
     for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
        int z=c.d[a][b];if(z<=b)continue;
        for(int t=0;t<n;t++)if(t!=a&&t!=b&&t!=z){
          int A=c.d[t][a],B=c.d[t][b],Z=c.d[t][z];
          mc+=c.d[A][B]==Z;
          pc+=(c.d[A][B]==z)+(c.d[A][Z]==b)+(c.d[B][Z]==a);
        }
     }
     assert(pc==12*p&&mc==2*m);seen++;
   }
   cout<<n<<" "<<seen<<" checks passed\n";
 }
}
