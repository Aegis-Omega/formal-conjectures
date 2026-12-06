\\ PARI/GP 2.15.2 or compatible, run with gp -fq numerical.gp.
E = ellinit([0, 0, 0, 0, 1]);
print("conductor=", ellglobalred(E)[1], " root_number=", ellrootno(E));
\p 60
L = lfuninit(E, [1, 1, 50]);
print("functional_equation_error_in_bits=", lfuncheckfeq(L));
line = lfunzeros(L, [0, 50], 32);
print("line_zeros=", line);
print("hardy_sign_brackets=", sum(j=1, #line, lfunhardy(L, line[j] - 1/10^8) * lfunhardy(L, line[j] + 1/10^8) < 0));
contour(L, m) = {
  my(v = [0, 2, 2 + 50*I, 50*I, 0], prev = lfunlambda(L, 0),
     winding = 0, maxstep = 0, minabs = abs(prev), z, step, k);
  for(e = 1, 4,
    k = m * abs(v[e+1] - v[e]);
    for(j = 1, k,
      z = lfunlambda(L, v[e] + j * (v[e+1] - v[e]) / k);
      step = arg(z / prev);
      winding += step;
      maxstep = max(maxstep, abs(step));
      minabs = min(minabs, abs(z));
      prev = z;
    );
  );
  print("mesh=1/",m," winding=",winding/(2*Pi)," max_phase_step=",maxstep," min_sample_abs=",minabs);
};
contour(L, 2);
contour(L, 4);
z = acosh(101/100)/log(2) + 2*Pi*I/log(2);
print("control_normalized_zero=", 1/2 + z);
print("control_multiplier_residual=", abs(101/50 - exp(z*log(2)) - exp(-z*log(2))));
print("original_completed_L_abs_at_control_zero=", abs(lfunlambda(L, 1 + z)));
\p 90
L = lfuninit(E, [1, 1, 50]);
contour(L, 8);
line = lfunzeros(L, [0, 50], 64);
print("line_zeros_refined=", line);
print("cusp_dimension_level_36_weight_2=", mfdim([36, 2], 1));
