// Branch-and-bound tree-size measurement for: for all a in simplex_{M}, exists window (k,W):
//   M/(W+1) * sum_{k<=i+j<k+W} a_i a_j >= kappa.   (a_i>=0, sum a_i=1)
// Box bound: l_i<-max(l_i,1-sum_{j!=i}u_j), then pair lower bound with l only.
#include <bits/stdc++.h>
using namespace std;
int M; double kappa;
struct Box{ double l[16],u[16]; };
vector<array<int,2>> wins; vector<double> fac;
bool tighten(Box&b){
  for(int it=0;it<2;it++){
    double sl=0,su=0; for(int i=0;i<M;i++){sl+=b.l[i];su+=b.u[i];}
    if(sl>1+1e-15||su<1-1e-15) return false;
    for(int i=0;i<M;i++){ b.l[i]=max(b.l[i],1-(su-b.u[i])); b.u[i]=min(b.u[i],1-(sl-b.l[i])); if(b.l[i]>b.u[i]+1e-15) return false;}
  }
  return true;
}
bool certified(const Box&b){
  double c[32]={0}; for(int i=0;i<M;i++)for(int j=0;j<M;j++) c[i+j]+=b.l[i]*b.l[j];
  double cs[34]; cs[0]=0; for(int s=0;s<2*M-1;s++) cs[s+1]=cs[s]+c[s];
  for(size_t r=0;r<wins.size();r++){ if(fac[r]*(cs[wins[r][0]+wins[r][1]]-cs[wins[r][0]])>=kappa) return true;}
  return false;
}
long long leaves=0,infeas=0,nodes=0; int maxdepth=0; long long cap;
void rec(Box b,int depth){
  nodes++; if(nodes>cap) return;
  if(!tighten(b)){infeas++;return;}
  if(certified(b)){leaves++;return;}
  maxdepth=max(maxdepth,depth);
  int bi=0; double bw=-1; for(int i=0;i<M;i++){double w=b.u[i]-b.l[i]; if(w>bw){bw=w;bi=i;}}
  double mid=(b.l[bi]+b.u[bi])/2;
  Box b1=b,b2=b; b1.u[bi]=mid; b2.l[bi]=mid; rec(b1,depth+1); rec(b2,depth+1);
}
int main(int argc,char**argv){
  M=atoi(argv[1]); kappa=atof(argv[2]); cap=argc>3?atoll(argv[3]):2000000000LL;
  int S=2*M-1; for(int w=1;w<=S;w++)for(int k=0;k+w<=S;k++){wins.push_back({k,w});fac.push_back((double)M/(w+1));}
  Box b; for(int i=0;i<M;i++){b.l[i]=0;b.u[i]=1;}
  rec(b,0);
  printf("M=%d kappa=%.4f c<=%.4f : nodes=%lld certified-leaves=%lld infeasible=%lld maxdepth=%d %s\n",M,kappa,sqrt(2/kappa),nodes,leaves,infeas,maxdepth,nodes>cap?"(CAP HIT)":"");
}
