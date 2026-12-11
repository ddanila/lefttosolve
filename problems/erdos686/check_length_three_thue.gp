\\ Run with gp -q < check_length_three_thue.gp.
{
  iferr(
  for(ratio_index = 1, 2,
    my(ratio = [4, 25][ratio_index], discriminant_factor = ratio^3 - ratio);
    my(field_data = thueinit(x^3-ratio, 1));
    my(right_sides = divisors(discriminant_factor), solution_count = 0);
    my(reconstructed = List(), separated = List());
    foreach(right_sides, d,
      my(solutions = thue(field_data, -d));
      foreach(solutions, pair,
        my(v = pair[1], u = pair[2]);
        if(ratio*u^3-v^3 != d, error("Invalid Thue solution"));
        solution_count++;
        if(u <= 0 || v <= 0 || gcd(u, v) != 1, next);
        my(scale_squared = (ratio*u-v)/d, scale);
        if(type(scale_squared) != "t_INT" || scale_squared <= 0, next);
        if(!issquare(scale_squared, &scale), next);
        my(A = scale*u, B = scale*v);
        if(B^3-B != ratio*(A^3-A), error("Invalid reconstructed pair"));
        if(A < 2, next);
        listput(reconstructed, [A, B]);
        if(B >= A+3, listput(separated, [A, B]));
      );
    );
    print("ratio ", ratio, ": ", #right_sides, " equations, ", solution_count,
      " integral Thue pairs; nonzero centered pairs ", Vec(reconstructed),
      "; separated pairs ", Vec(separated));
    if(#separated, error("Found a separated length-three witness"));
  ), E, print(E); quit(1));
  quit(0);
}
