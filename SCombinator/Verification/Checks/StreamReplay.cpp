// Compile from the package root. Reuse the same immutable arena and reference counting.
// Keep the full spine. The observer sees one bit after each literal head step.
#define ARENA_ONLY
#include "Nonempty.cpp"
#include <fstream>
int main(int argc,char**argv){
 check(argc==2);
 long long H=stoll(argv[1]);check(H>0);
 string name,ch;int x;long long leaves;
 check(bool(cin>>name>>x>>n>>ch>>leaves));check(x>0&&x<n);
 a.resize(n);a[1].par=1;
 for(int i=2;i<n;i++){int l,r;check(bool(cin>>l>>r));check(l>0&&r>0&&l<i&&r<i);a[i]={l,r,0,a[l].par^a[r].par};}
 cout<<name<<" "<<ch<<" leaves "<<leaves<<endl;
 unsigned char ring[65536]={};unsigned reg=0;
 for(long long h=1;h<=H;h++){
  while(x!=1){int l=a[x].l,r=a[x].r;inc(l);inc(r);drop(x);q.push_back(r);x=l;}
  check(q.size()>=3);
  int f=pop(),g=pop(),z=pop(),c=1-a[z].par;
  if(z==1)cout<<"flat "<<h<<endl;
  ring[h&65535]=c;reg=((reg<<1)|c)&131071;
  if(h>=53738){
   auto save=[&](){
    ofstream out("window-"+name+"-"+to_string(h)+".txt");
    for(int k=53737;k>=0;k--)out<<int(ring[(h-k)&65535]);
    out<<endl;check(bool(out));
   };
   if(h==H)save();
   if((reg&2047)==0b00011101111){save();cout<<"end "<<h<<endl;}
   if(reg==0b11100111001100110||reg==0b00011000110011001){
    auto b=[&](int d){return ring[(h-d)&65535];};
    if(c==b(1698)&&c==b(49537)&&c==b(51395))
     {save();cout<<"emit "<<h<<" "<<(c^b(53737))<<endl;}
   }
  }
  inc(z);q.push_back(app(g,z));q.push_back(z);x=f;
  if(h%100000000==0)cerr<<h<<" "<<a.size()<<" "<<q.size()<<endl;
 }
 cout<<"through "<<H<<endl;
}
