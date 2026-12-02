// Exact NCT search on all promised rows, independent of SAT/SMT.
// By Dom the Developer. Bits are numbered from zero, least significant first.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=__uint128_t;
struct Hash { std::size_t operator()(U x) const {
 std::uint64_t lo=static_cast<std::uint64_t>(x),hi=static_cast<std::uint64_t>(x>>64);
 return std::hash<std::uint64_t>{}(lo)^(std::hash<std::uint64_t>{}(hi)+0x9e3779b97f4a7c15ULL+(lo<<6)+(lo>>2));
}};
struct Gate {unsigned t,c;};
unsigned wires,rows; U mask,start=0,goal=0; std::uint64_t calls=0,expanded=0,transitions=0;
std::vector<Gate> gates; std::vector<unsigned> path,solution;
std::unordered_map<U,unsigned,Hash> failed;
U col(U s,unsigned t){return (s>>(t*rows))&mask;}
unsigned dist(U s){unsigned h=0;for(unsigned t=0;t<wires;t++)h+=col(s,t)!=col(goal,t);return h;}
bool visit(U s,unsigned budget,unsigned h){
 ++calls;if(!h){solution=path;return true;}if(h>budget)return false;
 auto hit=failed.find(s);if(hit!=failed.end()&&hit->second>=budget)return false;
 ++expanded;
 for(unsigned gi=0;gi<gates.size();gi++){
  ++transitions;auto g=gates[gi];U flip=mask;unsigned c=g.c;
  while(c){flip&=col(s,__builtin_ctz(c));c&=c-1;}
  if(!flip)continue;
  U old=col(s,g.t),next=old^flip,want=col(goal,g.t);
  unsigned nh=h-(old!=want)+(next!=want);if(nh>budget-1)continue;
  path.push_back(gi);if(visit(s^(flip<<(g.t*rows)),budget-1,nh))return true;path.pop_back();
 }
 auto it=failed.find(s);if(it==failed.end())failed.emplace(s,budget);else it->second=std::max(it->second,budget);
 return false;
}
bool prime(unsigned x){if(x<2)return false;for(unsigned d=2;d*d<=x;d++)if(x%d==0)return false;return true;}
int main(int argc,char**argv){
 if(argc!=3){std::cerr<<"usage: exhaustive_nct n maximum_gates\n";return 2;}
 unsigned n=std::stoul(argv[1]),limit=std::stoul(argv[2]);
 if(n<2||n>4||limit>14){std::cerr<<"bounded cases n=2..4, gates<=14 only\n";return 2;}
 wires=2*n;unsigned b=1u<<n;std::vector<unsigned> ins,outs;
 for(unsigned p=2;p<b;p++)if(prime(p))for(unsigned q=2;q<p;q++)if(prime(q)){ins.push_back(b*p+q);outs.push_back(p*q);}
 rows=ins.size();mask=(U{1}<<rows)-1;
 for(unsigned t=0;t<wires;t++){
  for(unsigned r=0;r<rows;r++){start|=U((ins[r]>>t)&1)<<(t*rows+r);goal|=U((outs[r]>>t)&1)<<(t*rows+r);}
  for(unsigned c=0;c<(1u<<wires);c++)if(!(c&(1u<<t))&&__builtin_popcount(c)<=2)gates.push_back({t,c});
 }
 auto began=std::chrono::steady_clock::now();bool found=visit(start,limit,dist(start));
 auto ns=std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now()-began).count();
 std::cout<<"{\"operand_bits\":"<<n<<",\"data_wires\":"<<wires<<",\"promised_rows\":"<<rows<<",\"allowed_gates\":"<<gates.size()<<",\"max_gates\":"<<limit<<",\"status\":\""<<(found?"SAT":"UNSAT")<<"\",\"initial_column_lower_bound\":"<<dist(start)<<",\"recursive_calls\":"<<calls<<",\"expanded_calls\":"<<expanded<<",\"candidate_transitions\":"<<transitions<<",\"cached_failed_states\":"<<failed.size()<<",\"elapsed_ns\":"<<ns<<",\"circuit\":[";
 for(unsigned i=0;i<solution.size();i++){auto g=gates[solution[i]];if(i)std::cout<<",";std::cout<<"{\"target\":"<<g.t<<",\"controls_mask\":"<<g.c<<"}";}
 std::cout<<"]}\n";
}
