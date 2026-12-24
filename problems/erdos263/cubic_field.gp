\\ Supply BOX as the path to the integer vectors emitted by cubic_box.cpp.
check(ok,msg)=if(!ok,error(msg))
inv(a,b,c,d)=a^4+6*c*a^3+(-2*b^2+9*c^2+27*d^2)*a^2+(-6*c*b^2-18*d*c*b+4*c^3)*a+b^4+4*d*b^3-c^2*b^2
{
f=x^3*a+b*x^2+c*x+d;
check(polresultant(f,subst(f,x,x+1),x)==a^2*inv(a,b,c,d),"resultant");
f=x^3+u*x+v;
s=Mod(-subst(f,x,x-1)*subst(f,x,x+1),f);
r=(u+1)^2*(4*u+1)+27*v^2;
check(norm(s)==r^2,"norm");
check(s==Mod((u+1)^2-3*(u+1)*x^2-9*v*x,f),"reduction");
quartic=(t^2-trace(s))^2-8*r*t-2*(trace(s)^2-trace(s^2));
check(quartic==(t+u+1)^2*((t-u-1)^2-4*(4*u+1)*(u+1))-108*(2*t+6*u+3)*v^2,"trace");
print("trace equation ",quartic);
}
squares(f,h)=if(!issquare(norm(h)),[],nfroots(f,x^2-h))
\\ Block all first-step signs with one Frobenius. A zero or odd relation
\\ precludes this particular obstruction.
blockers(f,L)={
  my(n=#L);
  for(mask=1,2^n-1,
    if(hammingweight(mask)%2,
      if(#squares(f,prod(i=1,n,if(bittest(mask,i-1),L[i],1))),return(0))));
  return(1);
}
classify(V)={
  my(a=V[1],b=V[2],c=V[3],d=V[4],f=y^3+b*y^2+a*c*y+a^2*d);
  if(!polisirreducible(f),return(-1));
  my(H=vector(5,i,Mod(subst(f,y,y+(i-4)*a),f)),S=-H[3]*H[5]);
  check(norm(S)==(a^5*inv(a,b,c,d))^2,"scaled norm");
  my(T=squares(f,S),L=List(),pass=0);
  if(!#T,return(0));
  for(i=1,#T,
    check(T[i]^2==S,"first");
    my(t=trace(T[i]),e=(t^2-trace(S))/2,r=norm(T[i]));
    check((S+e)*T[i]==t*S+r && S+e!=0,"recover");
    check((t^2-trace(S))^2==8*r*t+2*(trace(S)^2-trace(S^2)),"trace identity");
    my(h=H[3]^2+4*H[2]*T[i],W=squares(f,h));
    if(!#W,listput(L,h),
      pass=1;
      for(j=1,#W,
        check(W[j]^2==h,"second");
        my(U=W[j]*(S+e),V=H[3]^2*(S+e)^2+4*H[2]*(t*S+r)*(S+e));
        check(U^2==V && (trace(U)^2-trace(V))^2==8*norm(U)*trace(U)+2*(trace(V)^2-trace(V^2)),"second trace");
        listput(L,H[2]^2+2*H[1]*(W[j]-H[3])))));
  if(!pass,return(1));
  if(blockers(f,L),return(2),return(3));
}
{
box=readvec(getenv("BOX"));
for(i=1,#box,
  level=classify(box[i]);
  if(level>=0,print([box[i],level])));
print("done ",#box);
}
