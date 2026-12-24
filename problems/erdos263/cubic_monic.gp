\\ Independent rank and reduction checks for the monic sieve.
check(ok,msg)=if(!ok,error(msg))
{
for(i=1,2,
  r=[27,-27][i];
  E=ellinit([0,9,0,0,432*r]);
  G=[[0,108],[36,216]][i];
  rk=ellrank(E);
  check(rk[1]==1 && rk[2]==1 && ellorder(E,G)==0,"rank");
  check(elltors(E)[1]==1,"torsion");
  print([r,rk,elltors(E)]);
  for(j=1,2,
    p=[[13,17],[7,17]][i][j];
    check(E.disc%p!=0,"bad reduction");
    F=ellinit(E[1..5],p);
    k=ellorder(F,G);
    check(k==[[5,20],[6,8]][i][j],"order");
    if((i==1 && j==2)||(i==2 && j==1),check(ellcard(F)==k,"index"));
    print([p,ellcard(F),k,vector(k-1,n,lift(ellmul(F,G,n)))])
  )
);
}
