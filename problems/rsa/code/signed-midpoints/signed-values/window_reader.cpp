// Integer-interval reader retained from the preceding blind study.
#include "progression.hpp"
struct Result { Z low,high;size block_size,available_blocks,blocks_visited,tests; };
static Result locate(const Z& n, size max_degree,size max_blocks,
                     const Z* from=nullptr,const Z* through=nullptr) {
    const size nbits=bits(n), k=(nbits+1)/2;
    if(n<15 || mpz_even_p(n.get_mpz_t()) || nbits!=2*k) throw std::runtime_error("expected an even bit length and an odd balanced product");
    Z root;mpz_sqrt(root.get_mpz_t(),n.get_mpz_t());Z low=root+1;
    Z qmin=Z(1)<<(k-1);Z upper=(qmin<<1)-1;
    if(from && through) {
        if(*from<low || *through>upper || *through<*from)
            throw std::invalid_argument("invalid subinterval");
        low=*from;upper=*through;
    }
    Z length=upper-low+1;
    if(length<=0 || !mpz_fits_ulong_p(length.get_mpz_t())) throw std::runtime_error("interval exceeds the run budget");
    size L=length.get_ui(), B=1;
    while(B<=max_degree/2 && 2*B<=L/(2*B))B*=2;
    const size J=1+(L-1)/B;
    if(J>max_blocks)throw std::runtime_error("block budget exceeded");
    if(Z(B)*B+B/2>=qmin || Z(J)+B>=qmin) throw std::runtime_error("public denominator bound failed");
    Progression grid(n,B);const Z inv_B=inverse(Z(B),n);
    // f_1(i)=low+B*i. Build f_(2d)(i)=f_d(i)f_d(i+d/B).
    List values{low%n,(low+B)%n};
    for(size d=1;d<B;d*=2) {
        List w=grid.weights(values);
        List tail=grid.evaluate(w,Z(d+1),d);
        values.insert(values.end(),tail.begin(),tail.end());
        List offset=grid.evaluate(w,inv_B*d%n,2*d+1);
        for(size i=0;i<values.size();++i) values[i]=values[i]*offset[i]%n;
    }
    const Z target_width=from ? Z(B) : Z(low/4096);
    const size width=std::max<size>(1,std::min(target_width,length).get_ui());
    const size group=std::max<size>(1,width/B);
    size start_group=0,tests=0;
    Z acc=1;List w;
    for(size start=0;start<J;) {
        size count;List extra;const List* current=&values;
        if(start==0) count=std::min(J,B+1);
        else {
            count=std::min(J-start,B);
            if(w.empty())w=grid.weights(values);
            extra=grid.evaluate(w,Z(start),count);current=&extra;
        }
        for(size i=0;i<count;++i) {
            const size end=start+i+1;
            acc=acc*(*current)[i]%n;
            if(end-start_group<group && end!=J)continue;
            ++tests;
            if(mpz_jacobi(acc.get_mpz_t(),n.get_mpz_t())==0) {
                Z a=low+start_group*Z(B), b=low+end*Z(B)-1;
                if(b>upper)b=upper;
                if(b-a+1>width) {
                    // Only tiny inputs need this final subdivision.
                    for(Z x=a;x<=b;x+=width) {
                        Z y=x+width-1;if(y>b)y=b;Z product=1;
                        for(Z v=x;v<=y;++v)product=product*v%n;
                        ++tests;
                        if(mpz_jacobi(product.get_mpz_t(),n.get_mpz_t())==0) {a=x;b=y;break;}
                    }
                }
                return {a,b,B,J,end,tests};
            }
            start_group=end;acc=1;
        }
        start+=count;
    }
    throw std::runtime_error("no nonunit in the promised range");
}

int main(int argc,char** argv) {
    try {
        size cap=argc>1?std::stoul(argv[1]):131072, budget=argc>2?std::stoul(argv[2]):6000000;
        if(cap==0 || cap>1048576 || budget==0 || budget>100000000)throw std::invalid_argument("invalid resource budget");
        Z n;if(!(std::cin>>n))throw std::runtime_error("missing input");
        Z a,b;
        const bool refine=(argc>3 && std::string(argv[3])=="subinterval");
        if(refine && !(std::cin>>a>>b)) throw std::runtime_error("missing subinterval");
        auto r=locate(n,cap,budget,refine?&a:nullptr,refine?&b:nullptr);
        std::cout<<"{\"low\":\""<<r.low<<"\",\"high\":\""<<r.high<<"\",\"block_size\":"<<r.block_size
                 <<",\"available_blocks\":"<<r.available_blocks<<",\"blocks_visited\":"<<r.blocks_visited
                 <<",\"jacobi_tests\":"<<r.tests<<"}\n";
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 2;}
}
