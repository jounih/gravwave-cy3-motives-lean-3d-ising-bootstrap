// Exact additive Fourier inversion over a splitting field F_L.
// Input lines: p L root, with prime L > (p-1)^4 and root of order p.
// For nonzero s use the unique representative with sum x_i = 1.
#include <stdint.h>
#include <stdio.h>
#include <inttypes.h>
#include <string.h>
#include <stdlib.h>

typedef uint64_t word;
static word mod;
static word mul(word a, word b) { return (word)((__uint128_t)a*b % mod); }
static word power(word a, word e) {
    word out=1;
    while(e) {
        if(e&1) out=mul(out,a);
        a=mul(a,a);
        e >>= 1;
    }
    return out;
}
// Restrict output to nonzero base-field slices. The trace character on
// a+b sqrt(D) is psi(2a). No q by q multiplication table is allocated.
static void quadratic(int p, word root) {
    int D=2, q=p*p;
    int inverses[251]={0,1}, squares[251]={0};
    word phase[251]={1};
    for(int i=1;i<p;i++) {
        squares[i*i%p]=1;
        phase[i]=mul(phase[i-1],root);
        if(i>1) inverses[i]=p-(p/i)*inverses[p%i]%p;
    }
    while(squares[D]) D++;
    int *a=calloc(q,sizeof(int)), *b=calloc(q,sizeof(int)), *re=calloc(q,sizeof(int));
    word *kl=calloc(q,sizeof(word)), *moment=calloc(q,sizeof(word));
    if(!a || !b || !re || !kl || !moment) exit(4);
    for(int x=1;x<q;x++) {
        int u=x%p, v=x/p;
        int den=inverses[((u*u-D*v*v)%p+p)%p];
        a[x]=2*u*den%p;
        b[x]=(((-2*D*v)%p)*den%p+p)%p;
        re[x]=2*u%p;
    }
    for(int v=0;v<=p/2;v++) for(int u=0;u<p;u++) {
        word sum=0;
        for(int x=1;x<q;x++) {
            sum+=phase[(re[x]+u*a[x]+v*b[x])%p];
            if(sum>=mod) sum-=mod;
        }
        kl[u+p*v]=kl[u+p*((p-v)%p)]=sum;
    }
    word norm=power((word)q*q,mod-2);
    for(int m=3;m<=5;m++) {
        for(int c=1;c<q;c++) moment[c]=power(kl[c],m);
        printf("%d %d",p,m);
        for(int s=1;s<p;s++) {
            word sum=(power(q-1,m)+mod+((m%2)?2:-2))%mod;
            for(int c=1;c<q;c++) {
                int sc=(c%p*s)%p+p*((c/p*s)%p);
                sum=(sum+mul(moment[c],kl[sc]))%mod;
            }
            printf(" %" PRIu64,mul(sum,norm));
        }
        puts("");
    }
    free(a); free(b); free(re); free(kl); free(moment);
}

int main(int argc, char **argv) {
    int square=argc==2 && strcmp(argv[1],"--square")==0;
    if(argc!=1 && !square) return 2;
    int p;
    word root;
    while(scanf("%d %" SCNu64 " %" SCNu64, &p,&mod,&root)==3) {
        if(p<2 || p>251 || mod<=(word)(p-1)*(p-1)*(p-1)*(p-1)
           || mod>UINT64_MAX/4 || root<=1 || power(root,p)!=1) return 2;
        if(square) {
            if(p==2 || p>101) return 2;
            word q=(word)p*p;
            if(mod<=(q-1)*(q-1)*(q-1)*(q-1)) return 2;
            quadratic(p,root);
            continue;
        }
        word phase[251]={1}, kl[251]={0}, table[251], moment[251];
        int inv[251]={0,1};
        for(int i=1;i<p;i++) {
            phase[i]=mul(phase[i-1],root);
            if(i>1) inv[i]=p-(p/i)*inv[p%i]%p;
        }
        for(int c=1;c<p;c++) for(int x=1;x<p;x++)
            kl[c]=(kl[c]+phase[(x+c*inv[x])%p])%mod;
        word norm=power((word)p*p,mod-2);
        for(int m=3;m<=5;m++) {
            word total=1;
            for(int j=1;j<m;j++) total*=p-1;
            for(int c=1;c<p;c++) moment[c]=power(kl[c],m);
            table[0]=total;
            for(int s=1;s<p;s++) {
                word sum=(power(p-1,m)+mod+((m%2)?2:-2))%mod;
                for(int c=1;c<p;c++)
                    sum=(sum+mul(moment[c],kl[c*s%p]))%mod;
                table[s]=mul(sum,norm);
                if(table[s]>table[0]) return 3;
                table[0]-=table[s];
            }
            printf("%d %d",p,m);
            for(int s=0;s<p;s++) printf(" %" PRIu64,table[s]);
            puts("");
        }
    }
    return 0;
}
