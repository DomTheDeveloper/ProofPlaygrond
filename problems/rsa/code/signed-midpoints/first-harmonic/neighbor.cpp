#include <gmpxx.h>
#include <iostream>
#include <string>
int main(){
    std::string key; mpz_class n;
    while(std::cin>>key>>n){
        for(int offset:{-1,1}){
            mpz_class z=n+offset,r=z;
            unsigned long twos=mpz_scan1(r.get_mpz_t(),0);
            mpz_fdiv_q_2exp(r.get_mpz_t(),r.get_mpz_t(),twos);
            if(r>2 && mpz_probab_prime_p(r.get_mpz_t(),40)>0)
                std::cout<<key<<' '<<offset<<' '<<twos<<' '<<r<<'\n';
        }
    }
}
