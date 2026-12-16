\\ Run from repository root with PARI/GP.
v = eval(concat(readstr("problems/a087597/factors.json")));
if(#v!=210,error("width count"))
seen=Map();
check(w) = {
  my(t=1,prev=1);
  for(j=1,#v[w],
    my(p=v[w][j][1],e=v[w][j][2]);
    if(p<=prev || e<1,error("invalid factor list at ",w));
    if(!mapisdefined(seen,p),
      if(!isprime(p),error("nonprime factor at ",w));
      mapput(seen,p,1));
    t*=p^e;prev=p);
  if(t!=10^w-1,error("product mismatch at ",w))
}
for(w=1,#v,check(w);if(w%10==0,print(w," verified")))
print(#Vec(seen)," distinct primes")
