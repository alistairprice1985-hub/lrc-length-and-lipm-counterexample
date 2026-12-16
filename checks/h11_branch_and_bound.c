/* Exact branch-and-bound check of the H11 length formula for small redundancy.
   Written by Claude (Anthropic) for the public release; independent of the Lean proof.
   Build:  gcc -O3 -o h11_branch_and_bound checks/h11_branch_and_bound.c
   Run:    ./h11_branch_and_bound BMIN BMAX SECONDS      e.g.  ./h11_branch_and_bound 3 6 60
   For each q with 8q < 2^b it searches for a code of the length given by the formula and tries
   to exclude every code one longer. SECONDS limits each single search; an unfinished exclusion
   is reported as such and is not counted as a confirmation.                                   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
/* Every binary code with redundancy <= b, distance >= 4 and locality <= q-1 is, after a change of basis of the
   syndrome space, a set C of distinct nonzero vectors of F_2^b with no three summing to zero such that for some
   s <= b every vector has a 1 among its first s coordinates and each of those s coordinates is 1 on at most q
   vectors (an inclusion-minimal cover by light checks is linearly independent, since each check has a private
   point).  For fixed (b,q,s) this program decides by exhaustive branch and bound whether |C| >= T is possible. */
static int b,s,q,T,ncand,cand[256],pw[256],w[8],chosen_list[256],nch;
static unsigned char forb[256];
static long long nodes,node_limit; static int found; static double t_end;
static void dfs(int idx,int size){
  if(found) return;
  if(size>=T){found=1;return;}
  if(++nodes>node_limit || ((nodes&0xFFFFF)==0 && (double)clock()/CLOCKS_PER_SEC>t_end)){found=-1;return;}
  if(idx>=ncand) return;
  int capleft=0; for(int i=0;i<s;i++) capleft+=q-w[i];
  int R=0; for(int k=idx;k<ncand;k++) if(!forb[cand[k]]) R++;
  int add=capleft/pw[idx]; if(add>R) add=R;
  if(size+add<T) return;
  int v=cand[idx];
  if(!forb[v]){
    int ok=1; for(int i=0;i<s;i++) if(((v>>i)&1)&&w[i]>=q){ok=0;break;}
    if(ok){
      for(int i=0;i<s;i++) if((v>>i)&1) w[i]++;
      for(int k=0;k<nch;k++) forb[v^chosen_list[k]]++;
      chosen_list[nch++]=v;
      dfs(idx+1,size+1);
      nch--;
      for(int k=0;k<nch;k++) forb[v^chosen_list[k]]--;
      for(int i=0;i<s;i++) if((v>>i)&1) w[i]--;
      if(found) return;
    }
  }
  dfs(idx+1,size);
}
static int cmp(const void*x,const void*y){int a=*(const int*)x,c=*(const int*)y;
  int pa=__builtin_popcount(a&((1<<s)-1)),pc=__builtin_popcount(c&((1<<s)-1)); return pa!=pc?pa-pc:a-c;}
static int decide(int bb,int qq,int ss,int TT,double secs){
  b=bb;q=qq;s=ss;T=TT;ncand=0;nch=0;found=0;nodes=0;node_limit=4000000000LL;
  memset(forb,0,sizeof forb);memset(w,0,sizeof w);
  for(int v=1;v<(1<<b);v++) if(v&((1<<s)-1)) cand[ncand++]=v;
  qsort(cand,ncand,sizeof(int),cmp);
  for(int k=0;k<ncand;k++) pw[k]=__builtin_popcount(cand[k]&((1<<s)-1));
  t_end=(double)clock()/CLOCKS_PER_SEC+secs; dfs(0,0); return found;
}
static int formula(int b,int q){long N=1L<<b; if(8L*q>=N){long a=N/2,c=q+N/4;return (int)(a<c?a:c);}
  int j=0; while((N/q)>>(j+1)) j++; long t1=(long)j*q,t2=((long)(j+1)*(q+(N>>j)))/3; return (int)(t1>t2?t1:t2);}
int main(int argc,char**argv){
  int bmin=atoi(argv[1]),bmax=atoi(argv[2]); double secs=atof(argv[3]);
  for(int bb=bmin;bb<=bmax;bb++){
    int ok_all=1,inc=0;
    for(int qq=1;8*qq<(1<<bb);qq++){
      int F=formula(bb,qq); int ex=0,exs=0; long long nd=0;
      for(int ss=1;ss<=bb&&!ex;ss++){ if(ss*qq<F) continue; int r=decide(bb,qq,ss,F,secs); nd+=nodes; if(r==1){ex=1;exs=ss;} }
      int excl=1,unk=0;
      for(int ss=1;ss<=bb;ss++){ if(ss*qq<F+1) continue; int r=decide(bb,qq,ss,F+1,secs); nd+=nodes; if(r==1) excl=0; if(r==-1) unk=1; }
      const char*verdict = !ex? "NO WITNESS FOUND" : (!excl? "LONGER CODE FOUND (formula too small)" : (unk? "witness found; exclusion of n+1 not completed in time" : "CONFIRMED"));
      printf("b=%d q=%2d (locality %2d): formula n=%3d  witness with %d checks: %s  n+1 excluded: %s  [%lld nodes]  %s\n",
             bb,qq,qq-1,F,exs,ex?"yes":"no",(!excl)?"NO":(unk?"unfinished":"yes"),nd,verdict);
      fflush(stdout);
      if(!ex||!excl) ok_all=0; if(unk) inc++;
    }
    printf("== b=%d: %s; %d value(s) of q unfinished\n",bb,ok_all?"no disagreement with the formula":"DISAGREEMENT",inc); fflush(stdout);
  }
  return 0;
}
