\\ Symbolic checks for the singular parameter and shared-prime example.
check(ok,msg)=if(!ok,error(msg))
{
u=-(3*q^2+5)/4;v=-q*(q^2+1)/4;
f=x^3+u*x+v;
check(4*((u+1)^2*(4*u+1)+27*v^2)==-1,"parameter");
L=Mod(subst(f,x,x-1),f);M=Mod(subst(f,x,x-2),f);H=Mod(subst(f,x,x+1),f);
T=Mod(x^2+q*x+(q^2-1)/4,f);
check(T^2==-L*H,"first");
plus=16*norm(L^2+4*M*T);
minus=16*norm(L^2-4*M*T);
check(plus==-20412*q^6+24300*q^4+24624*q^3-15228*q^2+8208*q-8811,"plus");
check(minus==-26244*q^6-47628*q^4+23760*q^3+49788*q^2+7920*q+21837,"minus");
for(i=1,2,
  g=if(i==1,plus,minus);
  check(sum(j=0,5,abs(polcoef(g,j))*4^j)<-polcoef(g,6)*4^6,"bound"));
f=x*(p*x+1)*(p*(x+1)+1)+h*(x^2+2);
J=polresultant(f,subst(f,x,x+1),x)/(p^4*h);
check(denominator(J)==1 && subst(J,h,0)==8*p^6+16*p^5-2*p^4-8*p^3-10*p^2-4*p,"valuation");
f=subst(f,h,0);b=1+2*p;
gap=b^2*f+subst(f,x,x+2)-2*b*subst(f,x,x+1);
check(subst(gap,p,0)==0 && subst(deriv(gap,p),p,0)==0,"unit edge");
print("singular and shared prime identities verified")
}
