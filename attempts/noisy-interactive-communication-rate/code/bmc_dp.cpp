// Usage: g++ -O2 -std=c++17 bmc_dp.cpp -o bmc_dp && python3 bmc_gen.py T | ./bmc_dp   (see bmc_tree.py)
// g(S)=|S|*E[remaining rounds]; exact integer optimum of zero-error BMC simulation.
#include <cstdio>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <unordered_set>
#include <climits>
using namespace std; typedef unsigned long long u64;
int nX,nY,nP; vector<int> pi,pj,pt; vector<u64> rowm,colm;
unordered_map<u64,long long> memo;
bool terminal(u64 S){
  vector<int> r(nX,-1),c(nY,-1);
  for(int p=0;p<nP;p++) if(S>>p&1){
    if(r[pi[p]]==-1) r[pi[p]]=pt[p]; else if(r[pi[p]]!=pt[p]) return false;
    if(c[pj[p]]==-1) c[pj[p]]=pt[p]; else if(c[pj[p]]!=pt[p]) return false;}
  return true;}
long long g(u64 S){
  auto it=memo.find(S); if(it!=memo.end()) return it->second;
  if(terminal(S)){memo[S]=0;return 0;}
  vector<u64> R,C;
  for(int i=0;i<nX;i++) if(S&rowm[i]) R.push_back(S&rowm[i]);
  for(int j=0;j<nY;j++) if(S&colm[j]) C.push_back(S&colm[j]);
  int n=__builtin_popcountll(S); long long best=LLONG_MAX;
  unordered_set<u64> seen;
  vector<u64> Cu(1u<<C.size());
  for(u64 mb=1;mb<Cu.size();mb++){int k=__builtin_ctzll(mb);Cu[mb]=Cu[mb&(mb-1)]|C[k];}
  vector<u64> Ru(1u<<R.size());
  for(u64 ma=1;ma<Ru.size();ma++){int k=__builtin_ctzll(ma);Ru[ma]=Ru[ma&(ma-1)]|R[k];}
  for(u64 ma=1;ma<Ru.size();ma++) for(u64 mb=1;mb<Cu.size();mb++){
    u64 S1=Ru[ma]&Cu[mb]; if(!S1||S1==S) continue;
    if(!seen.insert(S1).second) continue;
    u64 S0=S&~S1;
    long long lb=0; bool t1=terminal(S1),t0=terminal(S0);
    if(!t1) lb+=__builtin_popcountll(S1); if(!t0) lb+=__builtin_popcountll(S0);
    if(n+lb>=best) continue;
    long long v=n+(t1?0:g(S1))+(t0?0:g(S0));
    if(v<best) best=v;}
  memo[S]=best; return best;}
int main(){cin>>nX>>nY>>nP; pi.resize(nP);pj.resize(nP);pt.resize(nP);rowm.assign(nX,0);colm.assign(nY,0);
  for(int p=0;p<nP;p++){cin>>pi[p]>>pj[p]>>pt[p]; rowm[pi[p]]|=1ULL<<p; colm[pj[p]]|=1ULL<<p;}
  u64 root=(nP==64)?~0ULL:((1ULL<<nP)-1);
  long long G=g(root);
  printf("pairs %d  g=%lld  E[rounds]=%lld/%d=%.6f  states %zu\n",nP,G,G,nP,(double)G/nP,memo.size());}
