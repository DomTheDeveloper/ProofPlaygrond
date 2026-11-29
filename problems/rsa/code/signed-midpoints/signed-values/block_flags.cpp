// List odd nonunit positions in a finite theta sum using the preceding
// experiment's polynomial grid. The test throughout is Jacobi(product,N)==0.
#include "progression.hpp"
#include <fstream>
#include <string>

static bool nonunit(const Z& product,const Z& n) {
    return mpz_jacobi(product.get_mpz_t(),n.get_mpz_t())==0;
}

static void inspect_positive_block(size j,size block_size,size cutoff,const Z& n) {
    const size first=2*(j*block_size)+1;
    const size last=std::min(cutoff,first+2*(block_size-1));
    for(size a=first;a<=last;) {
        size b=std::min(last,a+2*127);
        Z acc=1;
        for(size v=a;v<=b;v+=2) acc=acc*v%n;
        if(nonunit(acc,n)) {
            for(size v=a;v<=b;v+=2) {
                Z q=v;
                if(nonunit(q,n))std::cout<<v<<'\n';
            }
        }
        a=(b+1)|1;
    }
}

int main(int argc,char** argv) {
    try {
        Z n;size cutoff;
        if(!(std::cin>>n>>cutoff) || n<1000 || Z(cutoff)>=n || mpz_even_p(n.get_mpz_t()))
            throw std::runtime_error("invalid toy experiment input");
        size cap=argc>1?std::stoul(argv[1]):262144;
        if(cap>1048576 || cap==0 || cutoff>std::numeric_limits<size>::max()/4)
            throw std::runtime_error("invalid grid budget");
        const Z qmin=Z(1)<<((bits(n)+1)/2-1);
        const size number=(cutoff+1)/2;
        size B=1;
        while(B<=cap/2 && 2*B<=number/(2*B) && Z(2*B)*(2*B)+B<qmin) B*=2;
        size J=1+(number-1)/B;
        if(J>130000000 || Z(B)*B+B/2>=qmin || Z(J)+B>=qmin)
            throw std::runtime_error("grid outside the public denominator or time budget");
        Progression grid(n,B);
        const Z inv_B=inverse(Z(B),n);
        List vals{Z(1), (Z(1)+2*B)%n};
        for(size d=1;d<B;d*=2) {
            List w=grid.weights(vals);
            List tail=grid.evaluate(w,Z(d+1),d);
            vals.insert(vals.end(),std::make_move_iterator(tail.begin()),std::make_move_iterator(tail.end()));
            List().swap(tail);
            List off=grid.evaluate(w,inv_B*d%n,2*d+1);
            for(size i=0;i<vals.size();++i) vals[i]=vals[i]*off[i]%n;
        }
        List w;
        for(size start=0;start<J;) {
            const List* current=&vals;List fresh;
            size count=std::min(J,B+1);
            if(start) {
                if(w.empty())w=grid.weights(vals);
                count=std::min(B,J-start);
                fresh=grid.evaluate(w,Z(start),count);current=&fresh;
            }
            for(size a=0;a<count;) {
                size next=std::min(count,a+256);
                Z prod=1;
                for(size i=a;i<next;++i) prod=prod*(*current)[i]%n;
                if(nonunit(prod,n))
                    for(size i=a;i<next;++i)
                        if(nonunit((*current)[i],n)) inspect_positive_block(start+i,B,cutoff,n);
                a=next;
            }
            start+=count;
        }
        std::cerr<<B<<" "<<J<<"\n";
    } catch(const std::exception& error) {std::cerr<<error.what()<<"\n";return 2;}
}
