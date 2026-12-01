import SymbolicDagRoot
import SymbolicDagKernelBlock0
import SymbolicDagKernelBlock1
import SymbolicDagKernelBlock2
import SymbolicDagKernelBlock3
import SymbolicDagKernelBlock4
import SymbolicDagKernelBlock5
import SymbolicDagKernelBlock6
import SymbolicDagKernelBlock7
import SymbolicDagKernelBlock8
import SymbolicDagKernelBlock9
import SymbolicDagKernelBlock10
import SymbolicDagKernelBlock11
import SymbolicDagKernelBlock12
import SymbolicDagKernelBlock13

open OMA.S_oeis_a383586

set_option maxHeartbeats 2000000 in
theorem packedDagAllChecked (i : ℕ) (node : AffineMemoNode)
    (present : packedDagLookup i = some node) :
    affineMemoNodeCheckLookup 3466 packedDagTarget packedDagLookup node = true := by
  have bound := packedDagLookup_lt i node present
  by_cases h1696 : i < 1696
  · by_cases h832 : i < 832
    · by_cases h416 : i < 416
      · by_cases h192 : i < 192
        · by_cases h96 : i < 96
          · by_cases h32 : i < 32
            · exact packedDagBatch_sound 0 32 i node dagChecked0 (by omega) (by omega) present
            · by_cases h64 : i < 64
              · exact packedDagBatch_sound 32 32 i node dagChecked32 (by omega) (by omega) present
              · exact packedDagBatch_sound 64 32 i node dagChecked64 (by omega) (by omega) present
          · by_cases h128 : i < 128
            · exact packedDagBatch_sound 96 32 i node dagChecked96 (by omega) (by omega) present
            · by_cases h160 : i < 160
              · exact packedDagBatch_sound 128 32 i node dagChecked128 (by omega) (by omega) present
              · exact packedDagBatch_sound 160 32 i node dagChecked160 (by omega) (by omega) present
        · by_cases h288 : i < 288
          · by_cases h224 : i < 224
            · exact packedDagBatch_sound 192 32 i node dagChecked192 (by omega) (by omega) present
            · by_cases h256 : i < 256
              · exact packedDagBatch_sound 224 32 i node dagChecked224 (by omega) (by omega) present
              · exact packedDagBatch_sound 256 32 i node dagChecked256 (by omega) (by omega) present
          · by_cases h352 : i < 352
            · by_cases h320 : i < 320
              · exact packedDagBatch_sound 288 32 i node dagChecked288 (by omega) (by omega) present
              · exact packedDagBatch_sound 320 32 i node dagChecked320 (by omega) (by omega) present
            · by_cases h384 : i < 384
              · exact packedDagBatch_sound 352 32 i node dagChecked352 (by omega) (by omega) present
              · exact packedDagBatch_sound 384 32 i node dagChecked384 (by omega) (by omega) present
      · by_cases h608 : i < 608
        · by_cases h512 : i < 512
          · by_cases h448 : i < 448
            · exact packedDagBatch_sound 416 32 i node dagChecked416 (by omega) (by omega) present
            · by_cases h480 : i < 480
              · exact packedDagBatch_sound 448 32 i node dagChecked448 (by omega) (by omega) present
              · exact packedDagBatch_sound 480 32 i node dagChecked480 (by omega) (by omega) present
          · by_cases h544 : i < 544
            · exact packedDagBatch_sound 512 32 i node dagChecked512 (by omega) (by omega) present
            · by_cases h576 : i < 576
              · exact packedDagBatch_sound 544 32 i node dagChecked544 (by omega) (by omega) present
              · exact packedDagBatch_sound 576 32 i node dagChecked576 (by omega) (by omega) present
        · by_cases h704 : i < 704
          · by_cases h640 : i < 640
            · exact packedDagBatch_sound 608 32 i node dagChecked608 (by omega) (by omega) present
            · by_cases h672 : i < 672
              · exact packedDagBatch_sound 640 32 i node dagChecked640 (by omega) (by omega) present
              · exact packedDagBatch_sound 672 32 i node dagChecked672 (by omega) (by omega) present
          · by_cases h768 : i < 768
            · by_cases h736 : i < 736
              · exact packedDagBatch_sound 704 32 i node dagChecked704 (by omega) (by omega) present
              · exact packedDagBatch_sound 736 32 i node dagChecked736 (by omega) (by omega) present
            · by_cases h800 : i < 800
              · exact packedDagBatch_sound 768 32 i node dagChecked768 (by omega) (by omega) present
              · exact packedDagBatch_sound 800 32 i node dagChecked800 (by omega) (by omega) present
    · by_cases h1248 : i < 1248
      · by_cases h1024 : i < 1024
        · by_cases h928 : i < 928
          · by_cases h864 : i < 864
            · exact packedDagBatch_sound 832 32 i node dagChecked832 (by omega) (by omega) present
            · by_cases h896 : i < 896
              · exact packedDagBatch_sound 864 32 i node dagChecked864 (by omega) (by omega) present
              · exact packedDagBatch_sound 896 32 i node dagChecked896 (by omega) (by omega) present
          · by_cases h960 : i < 960
            · exact packedDagBatch_sound 928 32 i node dagChecked928 (by omega) (by omega) present
            · by_cases h992 : i < 992
              · exact packedDagBatch_sound 960 32 i node dagChecked960 (by omega) (by omega) present
              · exact packedDagBatch_sound 992 32 i node dagChecked992 (by omega) (by omega) present
        · by_cases h1120 : i < 1120
          · by_cases h1056 : i < 1056
            · exact packedDagBatch_sound 1024 32 i node dagChecked1024 (by omega) (by omega) present
            · by_cases h1088 : i < 1088
              · exact packedDagBatch_sound 1056 32 i node dagChecked1056 (by omega) (by omega) present
              · exact packedDagBatch_sound 1088 32 i node dagChecked1088 (by omega) (by omega) present
          · by_cases h1184 : i < 1184
            · by_cases h1152 : i < 1152
              · exact packedDagBatch_sound 1120 32 i node dagChecked1120 (by omega) (by omega) present
              · exact packedDagBatch_sound 1152 32 i node dagChecked1152 (by omega) (by omega) present
            · by_cases h1216 : i < 1216
              · exact packedDagBatch_sound 1184 32 i node dagChecked1184 (by omega) (by omega) present
              · exact packedDagBatch_sound 1216 32 i node dagChecked1216 (by omega) (by omega) present
      · by_cases h1472 : i < 1472
        · by_cases h1344 : i < 1344
          · by_cases h1280 : i < 1280
            · exact packedDagBatch_sound 1248 32 i node dagChecked1248 (by omega) (by omega) present
            · by_cases h1312 : i < 1312
              · exact packedDagBatch_sound 1280 32 i node dagChecked1280 (by omega) (by omega) present
              · exact packedDagBatch_sound 1312 32 i node dagChecked1312 (by omega) (by omega) present
          · by_cases h1408 : i < 1408
            · by_cases h1376 : i < 1376
              · exact packedDagBatch_sound 1344 32 i node dagChecked1344 (by omega) (by omega) present
              · exact packedDagBatch_sound 1376 32 i node dagChecked1376 (by omega) (by omega) present
            · by_cases h1440 : i < 1440
              · exact packedDagBatch_sound 1408 32 i node dagChecked1408 (by omega) (by omega) present
              · exact packedDagBatch_sound 1440 32 i node dagChecked1440 (by omega) (by omega) present
        · by_cases h1568 : i < 1568
          · by_cases h1504 : i < 1504
            · exact packedDagBatch_sound 1472 32 i node dagChecked1472 (by omega) (by omega) present
            · by_cases h1536 : i < 1536
              · exact packedDagBatch_sound 1504 32 i node dagChecked1504 (by omega) (by omega) present
              · exact packedDagBatch_sound 1536 32 i node dagChecked1536 (by omega) (by omega) present
          · by_cases h1632 : i < 1632
            · by_cases h1600 : i < 1600
              · exact packedDagBatch_sound 1568 32 i node dagChecked1568 (by omega) (by omega) present
              · exact packedDagBatch_sound 1600 32 i node dagChecked1600 (by omega) (by omega) present
            · by_cases h1664 : i < 1664
              · exact packedDagBatch_sound 1632 32 i node dagChecked1632 (by omega) (by omega) present
              · exact packedDagBatch_sound 1664 32 i node dagChecked1664 (by omega) (by omega) present
  · by_cases h2560 : i < 2560
    · by_cases h2112 : i < 2112
      · by_cases h1888 : i < 1888
        · by_cases h1792 : i < 1792
          · by_cases h1728 : i < 1728
            · exact packedDagBatch_sound 1696 32 i node dagChecked1696 (by omega) (by omega) present
            · by_cases h1760 : i < 1760
              · exact packedDagBatch_sound 1728 32 i node dagChecked1728 (by omega) (by omega) present
              · exact packedDagBatch_sound 1760 32 i node dagChecked1760 (by omega) (by omega) present
          · by_cases h1824 : i < 1824
            · exact packedDagBatch_sound 1792 32 i node dagChecked1792 (by omega) (by omega) present
            · by_cases h1856 : i < 1856
              · exact packedDagBatch_sound 1824 32 i node dagChecked1824 (by omega) (by omega) present
              · exact packedDagBatch_sound 1856 32 i node dagChecked1856 (by omega) (by omega) present
        · by_cases h1984 : i < 1984
          · by_cases h1920 : i < 1920
            · exact packedDagBatch_sound 1888 32 i node dagChecked1888 (by omega) (by omega) present
            · by_cases h1952 : i < 1952
              · exact packedDagBatch_sound 1920 32 i node dagChecked1920 (by omega) (by omega) present
              · exact packedDagBatch_sound 1952 32 i node dagChecked1952 (by omega) (by omega) present
          · by_cases h2048 : i < 2048
            · by_cases h2016 : i < 2016
              · exact packedDagBatch_sound 1984 32 i node dagChecked1984 (by omega) (by omega) present
              · exact packedDagBatch_sound 2016 32 i node dagChecked2016 (by omega) (by omega) present
            · by_cases h2080 : i < 2080
              · exact packedDagBatch_sound 2048 32 i node dagChecked2048 (by omega) (by omega) present
              · exact packedDagBatch_sound 2080 32 i node dagChecked2080 (by omega) (by omega) present
      · by_cases h2336 : i < 2336
        · by_cases h2208 : i < 2208
          · by_cases h2144 : i < 2144
            · exact packedDagBatch_sound 2112 32 i node dagChecked2112 (by omega) (by omega) present
            · by_cases h2176 : i < 2176
              · exact packedDagBatch_sound 2144 32 i node dagChecked2144 (by omega) (by omega) present
              · exact packedDagBatch_sound 2176 32 i node dagChecked2176 (by omega) (by omega) present
          · by_cases h2272 : i < 2272
            · by_cases h2240 : i < 2240
              · exact packedDagBatch_sound 2208 32 i node dagChecked2208 (by omega) (by omega) present
              · exact packedDagBatch_sound 2240 32 i node dagChecked2240 (by omega) (by omega) present
            · by_cases h2304 : i < 2304
              · exact packedDagBatch_sound 2272 32 i node dagChecked2272 (by omega) (by omega) present
              · exact packedDagBatch_sound 2304 32 i node dagChecked2304 (by omega) (by omega) present
        · by_cases h2432 : i < 2432
          · by_cases h2368 : i < 2368
            · exact packedDagBatch_sound 2336 32 i node dagChecked2336 (by omega) (by omega) present
            · by_cases h2400 : i < 2400
              · exact packedDagBatch_sound 2368 32 i node dagChecked2368 (by omega) (by omega) present
              · exact packedDagBatch_sound 2400 32 i node dagChecked2400 (by omega) (by omega) present
          · by_cases h2496 : i < 2496
            · by_cases h2464 : i < 2464
              · exact packedDagBatch_sound 2432 32 i node dagChecked2432 (by omega) (by omega) present
              · exact packedDagBatch_sound 2464 32 i node dagChecked2464 (by omega) (by omega) present
            · by_cases h2528 : i < 2528
              · exact packedDagBatch_sound 2496 32 i node dagChecked2496 (by omega) (by omega) present
              · exact packedDagBatch_sound 2528 32 i node dagChecked2528 (by omega) (by omega) present
    · by_cases h2976 : i < 2976
      · by_cases h2752 : i < 2752
        · by_cases h2656 : i < 2656
          · by_cases h2592 : i < 2592
            · exact packedDagBatch_sound 2560 32 i node dagChecked2560 (by omega) (by omega) present
            · by_cases h2624 : i < 2624
              · exact packedDagBatch_sound 2592 32 i node dagChecked2592 (by omega) (by omega) present
              · exact packedDagBatch_sound 2624 32 i node dagChecked2624 (by omega) (by omega) present
          · by_cases h2688 : i < 2688
            · exact packedDagBatch_sound 2656 32 i node dagChecked2656 (by omega) (by omega) present
            · by_cases h2720 : i < 2720
              · exact packedDagBatch_sound 2688 32 i node dagChecked2688 (by omega) (by omega) present
              · exact packedDagBatch_sound 2720 32 i node dagChecked2720 (by omega) (by omega) present
        · by_cases h2848 : i < 2848
          · by_cases h2784 : i < 2784
            · exact packedDagBatch_sound 2752 32 i node dagChecked2752 (by omega) (by omega) present
            · by_cases h2816 : i < 2816
              · exact packedDagBatch_sound 2784 32 i node dagChecked2784 (by omega) (by omega) present
              · exact packedDagBatch_sound 2816 32 i node dagChecked2816 (by omega) (by omega) present
          · by_cases h2912 : i < 2912
            · by_cases h2880 : i < 2880
              · exact packedDagBatch_sound 2848 32 i node dagChecked2848 (by omega) (by omega) present
              · exact packedDagBatch_sound 2880 32 i node dagChecked2880 (by omega) (by omega) present
            · by_cases h2944 : i < 2944
              · exact packedDagBatch_sound 2912 32 i node dagChecked2912 (by omega) (by omega) present
              · exact packedDagBatch_sound 2944 32 i node dagChecked2944 (by omega) (by omega) present
      · by_cases h3200 : i < 3200
        · by_cases h3072 : i < 3072
          · by_cases h3008 : i < 3008
            · exact packedDagBatch_sound 2976 32 i node dagChecked2976 (by omega) (by omega) present
            · by_cases h3040 : i < 3040
              · exact packedDagBatch_sound 3008 32 i node dagChecked3008 (by omega) (by omega) present
              · exact packedDagBatch_sound 3040 32 i node dagChecked3040 (by omega) (by omega) present
          · by_cases h3136 : i < 3136
            · by_cases h3104 : i < 3104
              · exact packedDagBatch_sound 3072 32 i node dagChecked3072 (by omega) (by omega) present
              · exact packedDagBatch_sound 3104 32 i node dagChecked3104 (by omega) (by omega) present
            · by_cases h3168 : i < 3168
              · exact packedDagBatch_sound 3136 32 i node dagChecked3136 (by omega) (by omega) present
              · exact packedDagBatch_sound 3168 32 i node dagChecked3168 (by omega) (by omega) present
        · by_cases h3296 : i < 3296
          · by_cases h3232 : i < 3232
            · exact packedDagBatch_sound 3200 32 i node dagChecked3200 (by omega) (by omega) present
            · by_cases h3264 : i < 3264
              · exact packedDagBatch_sound 3232 32 i node dagChecked3232 (by omega) (by omega) present
              · exact packedDagBatch_sound 3264 32 i node dagChecked3264 (by omega) (by omega) present
          · by_cases h3360 : i < 3360
            · by_cases h3328 : i < 3328
              · exact packedDagBatch_sound 3296 32 i node dagChecked3296 (by omega) (by omega) present
              · exact packedDagBatch_sound 3328 32 i node dagChecked3328 (by omega) (by omega) present
            · by_cases h3392 : i < 3392
              · exact packedDagBatch_sound 3360 32 i node dagChecked3360 (by omega) (by omega) present
              · exact packedDagBatch_sound 3392 6 i node dagChecked3392 (by omega) (by omega) present

theorem depthSixFirstFamilyPacked (S : ℕ) (lower : 473 ≤ S) (upper : S ≤ 3465)
    (member : packedDagTarget.getLsbD S = true) : ¬ diameterAtMost S 6 :=
  packedDagObstruction (packedDagRootSafe packedDagAllChecked) S lower upper member

#print axioms depthSixFirstFamilyPacked
