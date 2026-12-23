\\ PARI/GP 2.17.3. All height calculations below use exact rational
\\ coordinates and integer residues. No numerical p-adic root finding.
check(b,msg) = if(!b,error(msg))
E=ellinit([0,0,0,-48,16]);
B=ellinit([0,45,0,-93,-961]);
C=ellinit([0,-45,0,-189,3969]);
G=[-4,-12];
{
for(i=1,3,
  D=[E,B,C][i];
  R=ellrank(D);
  T=elltors(D);
  Dmin=ellminimalmodel(D,&iso);
  check(iso==[2,[0,-15,15][i],0,4],"minimal change");
  known=ellchangepoint([G,[-31,124],[-9,36]][i],iso);
  Rmin=ellrank(Dmin,1,[known]);
  check(Rmin[1]==1 && Rmin[2]==1 && ellorder(Dmin,known)==0,"minimal rank");
  print([ellglobalred(D)[1],R,T,ellsaturation(D,R[4],1200)]);
  check(R[1]==1 && R[2]==1 && T[1]==[1,1,3][i],"rank or torsion");
  for(j=1,4, q=[2,3,7,31][j]; print([i,q,elllocalred(D,q)]);
    check(elllocalred(D,q)[4]==[[1,3,1,1],[1,1,1,2],[1,3,3,1]][i][j],"component number"))
);
}
check(ellsaturation(E,[G],1200)==[G],"index check");
check(ellmul(E,G,2)==[8,12] && ellmul(E,G,3)==[0,4],"centres");
{
for(i=1,4,
  q=[2,3,7,31][i]; n=[10,9,8,26][i];
  check(valuation(ellmul(E,G,n)[1],q)==[-2,-4,-2,-2][i],"formal depth")
);
}
jet(F,P,p,mult=1)={
  my(m=mult*ellcard(F,p),N=lcm(m,6),Q=ellmul(F,P,N),w,Fmin=ellminimalmodel(F,&w));
  my(Z=ellchangepoint(Q,w),L=0,h=0,t=0,A=ellxn(ellinit(F,p),m)[1],u=P[1],v=P[2],d);
  check(ellisoncurve(F,P) && ellap(F,p)%p!=0 && F.disc%p && m%p && v%p,"bad local data");
  if(Q!=[0],
    check(valuation(Z[1],p)==-2 && ellisoncurve(Fmin,Z),"formal parameter");
    L=lift(Mod(-Q[1]/Q[2]/N,p^2))/p;
    h=lift((Mod(numerator(Z[1]),p^2)^(p-1)-1))/p*Mod(-1/N^2,p);
    t=h/L,
    check(ellorder(F,P)==3,"unexpected torsion")
  );
  d=subst(deriv(A),x,u)/subst(A,x,u)/m^2;
  return([L,lift(h),lift(d),lift(d-t/v)])
}
verified(F,P,p)={
  my(J=jet(F,P,p));
  check(J==jet(F,P,p,2),"auxiliary multiple mismatch");
  print([p,P,J]); return(J)
}
J1=verified(E,[0,4],13);
J2=verified(B,[-31,-124],13);
J3=verified(E,[0,4],11);
J4=verified(C,[63,252],11);
J5=verified(E,[8,12],11);
J6=verified(C,[7,28],11);
J7=verified(C,[0,63],11);
check([J1,J2,J3,J4,J5,J6,J7]==[[11,7,3,12],[3,0,4,4],[9,7,10,4],[0,0,7,7],[6,8,6,1],[1,10,10,1],[10,10,2,6]],"height table");
check((-2*J1[4]-62*J2[4]-2)%13==12,"minus finite");
check((2*J3[4]+126*J4[4]-2)%11==8,"plus one");
check((18*J5[4]+14*J6[4]-2)%11==30%11,"plus three");
check(J3[2]!=0 && J3[1]!=0 && J7[1]!=0,"infinity coefficient");
print("quotient checks passed")
