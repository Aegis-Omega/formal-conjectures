\\ PARI/GP 2.15.2. Completed functions use the classical coordinate, centre 1.
E=ellinit([0,0,0,0,1]);
dlog=[0,1,0,2,5,0,4,3];
an(n)={my(v=ellan(E,n),u=exp(2*Pi*I/3));vector(n,j,if(j%3,v[j]*u^dlog[j%9],0))};
dn(n)={my(v=an(n),u=exp(-Pi*I/9));vector(n,j,2*real(v[j]/u))};

initialize()={
  my(A=lfuncreate([an,1,[0,1],2,324,0]), e=exp(-2*Pi*I/9));
  print("root=",lfunrootres(A)[3]," error=",abs(lfunrootres(A)[3]-e));
  Ldata=lfuncreate([an,1,[0,1],2,324,e]);
  Ddata=lfuncreate([dn,0,[0,1],2,324,1]);
  print("twist_feq_bits=",lfuncheckfeq(Ldata)," control_feq_bits=",lfuncheckfeq(Ddata));
  my(v=dn(91));
  print("normalized_multiplicativity_defect_7_13=",v[91]/v[1]-(v[7]/v[1])*(v[13]/v[1]));
  L=lfuninit(Ldata,[1,3,151],1);
  D=lfuninit(Ddata,[1,3,151],1);
};

winding(F,x0,x1,y0,y1,m)={
  my(v=[x0+I*y0,x1+I*y0,x1+I*y1,x0+I*y1,x0+I*y0],
    prev=lfunlambda(F,v[1]), minabs=abs(prev), maxstep=0.0,
    total=0.0, k,z,step);
  for(i=1,4,
    k=ceil(m*abs(v[i+1]-v[i]));
    for(j=1,k,
      z=lfunlambda(F,v[i]+(v[i+1]-v[i])*(j/k));
      step=arg(z/prev);
      total+=step; minabs=min(minabs,abs(z));maxstep=max(maxstep,abs(step));
      prev=z;
    )
  );
  [round(total/(2*Pi)),maxstep,minabs]
};

line(F,y0,y1,mesh)={
  my(v=lfunzeros(F,[y0,y1],mesh),h=1/10^8);
  [#v,sum(i=1,#v,lfunhardy(F,v[i]-h)*lfunhardy(F,v[i]+h)<0)]
};

results(label,F,T,m)={
  print(label," T=",T," mesh=1/",m,
    " line_count_and_signs=",line(F,-T,T,4*m),
    " winding_max_step_min_abs=",winding(F,-2,4,-T,T,m));
};

findnz(F,z)={
  my(v);
  for(i=1,40,
    v=lfunlambda(F,z)/lfunlambda(F,z,1);
    z-=v;
    if(abs(v)<1e-60,break)
  );
  [z,abs(lfunlambda(F,z)),abs(v)]
};

locate(F,y0,y1,x0,x1,w)={
  my(z, ymid=(y0+y1)/2, xmid=(x0+x1)/2, a,b);
  if(w==0,return());
  if(y1-y0<1/8 && x1-x0<1/8,
    z=findnz(F,xmid+I*ymid);
    if(real(z[1])<=x0 || real(z[1])>=x1 || imag(z[1])<=y0 || imag(z[1])>=y1
        || z[3]>1e-55,error("Newton iterate missed the isolated box"));
    print("off_line_box=",[x0,x1,y0,y1]," winding=",w," newton=",z);
    return()
  );
  if(y1-y0>x1-x0,
    a=winding(F,x0,x1,y0,ymid,96)[1];
    b=winding(F,x0,x1,ymid,y1,96)[1];
    if(a+b!=w,error("inconsistent y split"));
    locate(F,y0,ymid,x0,x1,a); locate(F,ymid,y1,x0,x1,b),
    a=winding(F,x0,xmid,y0,y1,96)[1];
    b=winding(F,xmid,x1,y0,y1,96)[1];
    if(a+b!=w,error("inconsistent x split"));
    locate(F,y0,y1,x0,xmid,a); locate(F,y0,y1,xmid,x1,b)
  )
};

\p 100
initialize();
results("L", L, 30, 12);
results("D", D, 30, 12);
results("L", L, 150, 12);
results("D", D, 150, 12);
forstep(t=0,140,10,print("D right slab ",t,"..",t+10," ",winding(D,51/50,4,t,t+10,64)));
\p 130
initialize();
results("L", L, 30, 24);
results("D", D, 30, 24);
results("L", L, 150, 24);
results("D", D, 150, 24);
forstep(t=0,140,10, my(h=winding(D,51/50,4,t,t+10,128)); if(h[1]||h[2]>Pi/2,print("D refined right slab ",t,"..",t+10," ",h)); if(h[1],locate(D,t,t+10,51/50,4,h[1])));
