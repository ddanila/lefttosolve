\\ Optional independent Mordell-Weil sieve. The divisor proof never uses rank.
encode(P)=[numerator(P[1]),denominator(P[1]),numerator(P[2]),denominator(P[2])]
survey(a,r)={
  my(E=ellinit([0,9*a^2,0,0,432*r*a^2]),iso);
  if(!#E,return([a,r,"singular"]));
  my(F=ellminimalmodel(E,&iso),R=ellrank(F),T=elltors(F));
  if(R[2]!=#R[4],return([a,r,"incomplete",R[1],R[2],#R[4],T[1]]));
  my(W=if(R[2],ellsaturation(F,R[4],83),[]),V=concat(W,T[3]));
  my(U=vector(#V,i,encode(ellchangepointinv(V[i],iso))));
  return([a,r,"checked",R[2],T[1],U]);
}
{
for(i=1,#(rows=readvec(getenv("CURVES"))),
  a=rows[i][1];r=rows[i][2];setrand(1);
  iferr(print(alarm(4,survey(a,r))),err,print([a,r,"timeout"]),errname(err)=="e_ALARM"))
}
