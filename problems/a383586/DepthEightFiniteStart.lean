namespace OMA.S_oeis_a383586

theorem depthEightTupleObstruction (n a b c e : ℕ) (sum : a + b + c + e = n)
    (rejected : canEmptyFour 8 a b c e = false) : ¬ diameterAtMost n 8 := by
  intro upper
  have reached := upper ![a, b, c, e] (by simpa [total, Fin.sum_univ_four] using sum)
  have accepted := (canEmptyCheckFast_spec 8 _).mpr reached
  rw [← canEmptyFour_spec, rejected] at accepted
  contradiction

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2877 : ¬ diameterAtMost 2877 8 :=
  depthEightTupleObstruction 2877 229 259 959 1430 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2878 : ¬ diameterAtMost 2878 8 :=
  depthEightTupleObstruction 2878 16 53 993 1816 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2879 : ¬ diameterAtMost 2879 8 :=
  depthEightTupleObstruction 2879 263 453 758 1405 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2880 : ¬ diameterAtMost 2880 8 :=
  depthEightTupleObstruction 2880 16 59 1006 1799 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2881 : ¬ diameterAtMost 2881 8 :=
  depthEightTupleObstruction 2881 293 565 667 1356 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2882 : ¬ diameterAtMost 2882 8 :=
  depthEightTupleObstruction 2882 88 319 1044 1431 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2883 : ¬ diameterAtMost 2883 8 :=
  depthEightTupleObstruction 2883 310 397 564 1612 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2884 : ¬ diameterAtMost 2884 8 :=
  depthEightTupleObstruction 2884 13 118 914 1839 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2885 : ¬ diameterAtMost 2885 8 :=
  depthEightTupleObstruction 2885 137 278 698 1772 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2886 : ¬ diameterAtMost 2886 8 :=
  depthEightTupleObstruction 2886 88 362 473 1963 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2887 : ¬ diameterAtMost 2887 8 :=
  depthEightTupleObstruction 2887 92 373 708 1714 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2888 : ¬ diameterAtMost 2888 8 :=
  depthEightTupleObstruction 2888 107 123 493 2165 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2889 : ¬ diameterAtMost 2889 8 :=
  depthEightTupleObstruction 2889 284 394 679 1532 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2890 : ¬ diameterAtMost 2890 8 :=
  depthEightTupleObstruction 2890 40 235 878 1737 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2891 : ¬ diameterAtMost 2891 8 :=
  depthEightTupleObstruction 2891 193 199 689 1810 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586

namespace OMA.S_oeis_a383586

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2892 : ¬ diameterAtMost 2892 8 :=
  depthEightTupleObstruction 2892 17 302 1002 1571 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2893 : ¬ diameterAtMost 2893 8 :=
  depthEightTupleObstruction 2893 264 385 812 1432 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2894 : ¬ diameterAtMost 2894 8 :=
  depthEightTupleObstruction 2894 26 53 946 1869 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2895 : ¬ diameterAtMost 2895 8 :=
  depthEightTupleObstruction 2895 463 482 485 1465 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2896 : ¬ diameterAtMost 2896 8 :=
  depthEightTupleObstruction 2896 7 563 963 1363 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2897 : ¬ diameterAtMost 2897 8 :=
  depthEightTupleObstruction 2897 128 393 464 1912 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2898 : ¬ diameterAtMost 2898 8 :=
  depthEightTupleObstruction 2898 89 97 699 2013 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2899 : ¬ diameterAtMost 2899 8 :=
  depthEightTupleObstruction 2899 136 324 587 1852 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2900 : ¬ diameterAtMost 2900 8 :=
  depthEightTupleObstruction 2900 145 326 951 1478 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2901 : ¬ diameterAtMost 2901 8 :=
  depthEightTupleObstruction 2901 376 613 945 967 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2902 : ¬ diameterAtMost 2902 8 :=
  depthEightTupleObstruction 2902 33 466 838 1565 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2903 : ¬ diameterAtMost 2903 8 :=
  depthEightTupleObstruction 2903 107 307 771 1718 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2904 : ¬ diameterAtMost 2904 8 :=
  depthEightTupleObstruction 2904 23 60 977 1844 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2905 : ¬ diameterAtMost 2905 8 :=
  depthEightTupleObstruction 2905 119 533 581 1672 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2906 : ¬ diameterAtMost 2906 8 :=
  depthEightTupleObstruction 2906 8 33 1004 1861 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2907 : ¬ diameterAtMost 2907 8 :=
  depthEightTupleObstruction 2907 466 503 524 1414 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2908 : ¬ diameterAtMost 2908 8 :=
  depthEightTupleObstruction 2908 19 601 963 1325 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2909 : ¬ diameterAtMost 2909 8 :=
  depthEightTupleObstruction 2909 100 409 896 1504 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2910 : ¬ diameterAtMost 2910 8 :=
  depthEightTupleObstruction 2910 193 485 785 1447 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2911 : ¬ diameterAtMost 2911 8 :=
  depthEightTupleObstruction 2911 128 196 1145 1442 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2912 : ¬ diameterAtMost 2912 8 :=
  depthEightTupleObstruction 2912 75 139 1111 1587 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2913 : ¬ diameterAtMost 2913 8 :=
  depthEightTupleObstruction 2913 309 353 723 1528 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2914 : ¬ diameterAtMost 2914 8 :=
  depthEightTupleObstruction 2914 32 132 489 2261 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2915 : ¬ diameterAtMost 2915 8 :=
  depthEightTupleObstruction 2915 286 341 922 1366 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2916 : ¬ diameterAtMost 2916 8 :=
  depthEightTupleObstruction 2916 17 254 1007 1638 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2917 : ¬ diameterAtMost 2917 8 :=
  depthEightTupleObstruction 2917 128 188 999 1602 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2918 : ¬ diameterAtMost 2918 8 :=
  depthEightTupleObstruction 2918 43 321 575 1979 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2919 : ¬ diameterAtMost 2919 8 :=
  depthEightTupleObstruction 2919 384 561 973 1001 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2920 : ¬ diameterAtMost 2920 8 :=
  depthEightTupleObstruction 2920 11 107 1085 1717 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2921 : ¬ diameterAtMost 2921 8 :=
  depthEightTupleObstruction 2921 133 261 687 1840 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2922 : ¬ diameterAtMost 2922 8 :=
  depthEightTupleObstruction 2922 72 93 944 1813 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2923 : ¬ diameterAtMost 2923 8 :=
  depthEightTupleObstruction 2923 142 593 613 1575 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2924 : ¬ diameterAtMost 2924 8 :=
  depthEightTupleObstruction 2924 49 471 929 1475 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2925 : ¬ diameterAtMost 2925 8 :=
  depthEightTupleObstruction 2925 464 698 788 975 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2926 : ¬ diameterAtMost 2926 8 :=
  depthEightTupleObstruction 2926 133 442 527 1824 (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem depthEightObstruction2927 : ¬ diameterAtMost 2927 8 :=
  depthEightTupleObstruction 2927 134 354 515 1924 (by decide) (by decide +kernel)

end OMA.S_oeis_a383586
