#include <cstdlib>
#include <sys/mman.h>
#include <unistd.h>
#include <cstdio>
#include <new>
// Literal head contractions using an immutable DAG and the suffix lemma in Appendix B.
// One reference for each live pointer. Static nodes live throughout the run.
#include <iostream>
#include <vector>
#include <string>
#include <stdexcept>
using namespace std;
struct Cell {unsigned l:31; unsigned par:1; int r,refs; Cell(int u=0,int v=0,int k=0,int p=0):l(u),par(p),r(v),refs(k){} }; 
// File-backed storage keeps cold, still reachable subtrees out of RAM.
// The configured slot limit is a hard failure, never a reason to omit a contraction.
struct Arena {
 #ifndef SLOT_LIMIT
#define SLOT_LIMIT 5200000
#endif
 static constexpr size_t limit=SLOT_LIMIT;
 FILE* file=nullptr;
 Arena(){char path[]=".replay-XXXXXX";int fd=mkstemp(path);check_fd(fd);unlink(path);file=fdopen(fd,"w+b");}
 static void check_fd(int fd){if(fd<0)throw runtime_error("scratch file");}
 Cell* slots=nullptr;
 int count=0;
 void resize(int k){
  if(!file || ftruncate(fileno(file),limit*sizeof(Cell)))throw runtime_error("temporary file");
  slots=(Cell*)mmap(nullptr,limit*sizeof(Cell),PROT_READ|PROT_WRITE,MAP_SHARED,fileno(file),0);
  if(slots==MAP_FAILED)throw runtime_error("mmap");
  for(int i=0;i<k;i++)push_back(Cell());
 }
 void push_back(Cell c){
  if(count>=int(limit))throw runtime_error("storage limit");
  new(slots+count++) Cell(c);
 }
 Cell& operator[](int i){return slots[i];}
 int size(){return count;}
 ~Arena(){if(slots && slots!=MAP_FAILED)munmap(slots,limit*sizeof(Cell));if(file)fclose(file);}
} a;
vector<int> spare,garbage,q;
int n;
inline void check(bool b){if(!b)throw runtime_error("invalid trace");}
inline void inc(int u){if(u>=n)++a[u].refs;}
inline void drop(int u){
 if(u<n||--a[u].refs)return;
 garbage.push_back(u);
 while(!garbage.empty()){
  int k=garbage.back();garbage.pop_back();spare.push_back(k);
  for(int v:{int(a[k].l),a[k].r})if(v>=n&&!--a[v].refs)garbage.push_back(v);
 }
}
inline int app(int g,int z){
 Cell c={g,z,1,a[g].par^a[z].par};
 if(spare.empty()){a.push_back(c);return int(a.size())-1;}
 int i=spare.back();spare.pop_back();a[i]=c;return i;
}
inline int pop(){int v=q.back();q.pop_back();return v;}
int main(){
 string name,expected,raw;long long J;int x,T[107][2][2];
 check(bool(cin>>name>>J>>expected>>x>>n));check(x>0&&x<n);
 for(int i=1;i<=106;i++)for(auto& arc:T[i]){
  check(bool(cin>>arc[0]>>arc[1]));check(arc[1]>=1&&arc[1]<=106);
 }
 a.resize(n);a[1].par=1;
 for(int i=2;i<n;i++){int l,r;check(bool(cin>>l>>r));check(l>0&&r>0&&l<i&&r<i);a[i]={l,r,0,a[l].par^a[r].par};}
 long long commit=-1,flat=-1,alarm=-1;int state=1,last=0;
 int reg=0,ring[65536]={};string sent;
 long long through=0;
 for(long long h=0;h<J;h++){
  through=h+1;
  if(h%100000000==0)cerr<<h<<" "<<a.size()<<" "<<spare.size()<<endl;
  while(x!=1){int l=a[x].l,r=a[x].r;inc(l);inc(r);drop(x);q.push_back(r);x=l;}
  check(q.size()>=3);
  int f=pop(),g=pop(),z=pop();
  if(q.size()>220){auto end=q.end()-75;for(auto it=q.begin();it!=end;it++)drop(*it);q.erase(q.begin(),end);}
  if(z==1){check(flat<0);flat=h;}
  int b=1-a[z].par;
  ring[h&65535]=b;reg=((reg<<1)|b)&131071;
  if(h>=53737&&(reg==118374||reg==12697)){
   auto bit=[&](int d){return ring[(h-d)&65535];};
   if(bit(1698)==b&&bit(49537)==b&&bit(51395)==b){
    sent+=char('0'+(b^bit(53737)));cout<<"data "<<h+1<<" "<<sent.back()<<endl;
    check(name.substr(4,sent.size())==sent&&commit<0);
   }
  }
  last=((last<<1)+b)&2047;
  if(h>=10&&last==0b00011101111){check(alarm<0);alarm=h+1;}
  if(commit<0){
   auto arc=T[state][b];state=arc[1];
   if(arc[0]==3){commit=h+1;check(sent==name.substr(4));}
   else if(arc[0])raw+=char('0'+arc[0]-1);
  }
  inc(z);q.push_back(app(g,z));q.push_back(z);x=f;
  if(commit>=0&&through==commit+128)break;
 }
 string word;
 for(size_t i=26;i+13<=raw.size();i+=13)word+=raw[i+3];
 cout<<name<<" raw "<<raw<<" output "<<word<<" commit "<<commit<<" flat_from "<<flat<<" alarm "<<alarm<<" through "<<through<<endl;
 if(commit<0||through<commit+128){cerr<<"inconclusive prefix"<<endl;return 2;}
 check(raw==expected&&word==name.substr(4)&&commit==flat&&alarm==commit+12&&sent==word);
}
