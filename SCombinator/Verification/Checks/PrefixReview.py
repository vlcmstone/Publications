"""Finite check of the complete-cell formula in section 9."""
import itertools
n=0
for r in range(11):
 for p in itertools.product("01",repeat=r):
  y="".join(p)
  raw="1101"+"0"*9+"".join("011"+b+"0"*9 for b in "1"+y)
  q=''
  for k in range(len(raw)+1):
   if k>26 and not k%13:q+=raw[k-10]
   assert q==y[:max(0,k-26)//13] and y.startswith(q)
   n+=1
  assert q==y
print(n)

