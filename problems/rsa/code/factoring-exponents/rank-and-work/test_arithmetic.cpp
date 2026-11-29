#define BLOCK_FACTOR_TEST
#include "block_factor.cpp"
#include <cassert>

int main(){
    gmp_randclass rng(gmp_randinit_mt);rng.seed(526369);
    int products=0, shifts=0;
    for(unsigned bits:{3,7,15,31,32,48,63,64,65,80,96,120,126,127}){
        for(int j=0;j<24;j++){
            Z n=rng.get_z_bits(bits);
            mpz_setbit(n.get_mpz_t(),bits-1);mpz_setbit(n.get_mpz_t(),0);
            CompactMod a(n);
            for(int k=0;k<35;k++){
                Z x=rng.get_z_range(n),y=rng.get_z_range(n);
                if(k==0){x=n-1;y=n-1;}
                if(k==1){x=0;y=n-1;}
                U128 u=a.encode(x),v=a.encode(y);
                assert(a.mul(u,v)==a.encode(x*y%n));
                assert(a.add(u,v)==a.encode((x+y)%n));
                assert(a.divisor(a.delta(u,v))==gcd(x-y,n));
                products++;
            }
        }
    }
    for(Z n:{Z(1009),Z(1009*1013),Z("2147483647"),Z("18446744073709551557")}){
        for(size_t m:{1,2,3,4,7,8,16,31,64}){
            Vec coefficients(m+1);
            for(auto& c:coefficients) c=rng.get_z_range(n);
            auto at=[&](size_t x){
                Z value=0;
                for(auto it=coefficients.rbegin();it!=coefficients.rend();it++) value=(value*x+*it)%n;
                return value;
            };
            Vec v(m+1);
            for(size_t x=0;x<=m;x++) v[x]=at(x);
            Stats stats; extend(v,4*m+1,n,stats);
            for(size_t x=0;x<v.size();x++) assert(v[x]==at(x));
            shifts++;
        }
    }
    for(size_t end:{4,5}){
        Vec v={1,2,3};Stats stats;
        try{extend(v,end,15,stats);assert(false);}
        catch(const Found& f){assert(f.factor==3 || f.factor==5);}
    }
    for(Z n:{Z(15),Z(35),Z(143),Z(561),Z(1105),Z(1729),Z(1009*1013)}){
        for(size_t budget:{0,1,64,1024}){
            Stats stats;Z d=split(n,stats,budget);
            assert(d>1 && d<n && n%d==0);
        }
    }
    std::cout<<products<<" Montgomery products, sums and gcds matched GMP; "
             <<shifts<<" interpolation tables matched direct polynomial evaluations. "
             <<"Both nonunit-denominator cases and bounded fallback passed.\n";
}
