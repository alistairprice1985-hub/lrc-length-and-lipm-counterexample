/* Exhaustive check of the H11 length formula for redundancy b = 3, 4, 5.
   Written by Claude (Anthropic) for the public release; independent of the Lean proof.
   Build and run:  gcc -O3 -o h11_exhaustive checks/h11_exhaustive.c && ./h11_exhaustive
   It enumerates every admissible column set (64, 3,049 and 2,534,530 sets) and compares the
   largest length for each q with the formula. Runs in about a second.                      */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
/* Enumerate every set C of distinct nonzero vectors of F_2^b with no three summing to zero.
   For each, q(C) = max over x in C of min over linear forms f with f(x)=1 of |{y in C : f(y)=1}|.
   best[q] = largest |C| with q(C) = q.  M(b,q) = max_{q' <= q} best[q'].                         */
static int b, NP; static uint32_t S[32]; static int best[40]; static unsigned long long ncaps;
static inline int par(uint32_t v){ return __builtin_parity(v); }
static void eval(uint32_t cap, int size){
    ncaps++;
    if(size==0) return;
    int worst=0;
    for(uint32_t rest=cap; rest; rest&=rest-1){
        int x=__builtin_ctz(rest); int mn=99;
        for(int f=1; f<=NP; f++) if(par((uint32_t)f & (uint32_t)x)){ int c=__builtin_popcount(cap & S[f]); if(c<mn) mn=c; }
        if(mn>worst) worst=mn;
    }
    if(size>best[worst]) best[worst]=size;
}
static void dfs(int next, uint32_t cap, uint32_t forb, int size){
    eval(cap,size);
    for(int v=next; v<=NP; v++){
        if((forb>>v)&1) continue;
        uint32_t nf=forb | (1u<<v);
        for(uint32_t rest=cap; rest; rest&=rest-1){ int y=__builtin_ctz(rest); nf |= 1u<<(v^y); }
        dfs(v+1, cap|(1u<<v), nf, size+1);
    }
}
static int formula(int b,int q){
    long N=1L<<b;
    if(8L*q>=N){ long a=N/2, c=q+N/4; return (int)(a<c?a:c); }
    int j=0; while((N/q)>>(j+1)) j++;            /* j = floor(log2(N/q)) */
    long t1=(long)j*q, t2=((long)(j+1)*(q+(N>>j)))/3;
    return (int)(t1>t2?t1:t2);
}
int main(void){
    for(b=3;b<=5;b++){
        NP=(1<<b)-1; memset(best,0,sizeof best); ncaps=0;
        for(int f=1;f<=NP;f++){ S[f]=0; for(int y=1;y<=NP;y++) if(par((uint32_t)f&(uint32_t)y)) S[f]|=1u<<y; }
        dfs(1,0,1u,0);
        printf("b=%d  admissible sets enumerated=%llu\n",b,ncaps);
        int run=0, ok=1;
        for(int q=1;q<=(1<<(b-1));q++){ if(best[q]>run) run=best[q]; int F=formula(b,q);
            printf("   q=%2d  exhaustive max length=%2d  formula=%2d  %s\n",q,run,F,run==F?"agree":"DISAGREE"); if(run!=F) ok=0; }
        printf("   -> %s\n", ok?"formula confirmed for every q at this b":"MISMATCH");
    }
    printf("formula spot values: M(6,5)=%d M(7,5)=%d M(8,5)=%d M(7,4)=%d\n",formula(6,5),formula(7,5),formula(8,5),formula(7,4));
    return 0;
}
