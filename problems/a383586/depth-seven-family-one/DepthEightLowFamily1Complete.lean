import DepthEightLowFamily1Assembly
import DepthEightLowFamily1Batch0
import DepthEightLowFamily1Batch1
import DepthEightLowFamily1Batch2
import DepthEightLowFamily1Batch3
import DepthEightLowFamily1Batch4
import DepthEightLowFamily1Batch5
import DepthEightLowFamily1Batch6
import DepthEightLowFamily1Batch7
import DepthEightLowFamily1Batch8
import DepthEightLowFamily1Batch9
import DepthEightLowFamily1Batch10
import DepthEightLowFamily1Batch11
import DepthEightLowFamily1Batch12
import DepthEightLowFamily1Batch13
import DepthEightLowFamily1Batch14
import DepthEightLowFamily1Batch15
import DepthEightLowFamily1Batch16
import DepthEightLowFamily1Batch17
import DepthEightLowFamily1Batch18
import DepthEightLowFamily1Batch19
import DepthEightLowFamily1Batch20
import DepthEightLowFamily1Batch21
import DepthEightLowFamily1Batch22
import DepthEightLowFamily1Batch23
import DepthEightLowFamily1Batch24
import DepthEightLowFamily1Batch25
import DepthEightLowFamily1Batch26
import DepthEightLowFamily1Batch27
import DepthEightLowFamily1Batch28
import DepthEightLowFamily1Batch29
import DepthEightLowFamily1Batch30
import DepthEightLowFamily1Batch31
import DepthEightLowFamily1Batch32
import DepthEightLowFamily1Batch33
import DepthEightLowFamily1Batch34
import DepthEightLowFamily1Batch35
import DepthEightLowFamily1Batch36
import DepthEightLowFamily1Batch37
import DepthEightLowFamily1Batch38
import DepthEightLowFamily1Batch39
import DepthEightLowFamily1Batch40
import DepthEightLowFamily1Batch41
import DepthEightLowFamily1Batch42
import DepthEightLowFamily1Batch43
import DepthEightLowFamily1Batch44
import DepthEightLowFamily1Batch45
import DepthEightLowFamily1Batch46
import DepthEightLowFamily1Batch47
import DepthEightLowFamily1Batch48
import DepthEightLowFamily1Batch49
import DepthEightLowFamily1Batch50
import DepthEightLowFamily1Batch51
import DepthEightLowFamily1Batch52
import DepthEightLowFamily1Batch53
import DepthEightLowFamily1Batch54
import DepthEightLowFamily1Batch55
import DepthEightLowFamily1Batch56
import DepthEightLowFamily1Batch57
import DepthEightLowFamily1Batch58
import DepthEightLowFamily1Batch59
import DepthEightLowFamily1Batch60
import DepthEightLowFamily1Batch61
import DepthEightLowFamily1Batch62
import DepthEightLowFamily1Batch63
import DepthEightLowFamily1Batch64
import DepthEightLowFamily1Batch65
import DepthEightLowFamily1Batch66
import DepthEightLowFamily1Batch67
import DepthEightLowFamily1Batch68
import DepthEightLowFamily1Batch69
import DepthEightLowFamily1Batch70
import DepthEightLowFamily1Batch71
import DepthEightLowFamily1Batch72
import DepthEightLowFamily1Batch73
import DepthEightLowFamily1Batch74
import DepthEightLowFamily1Batch75
import DepthEightLowFamily1Batch76
import DepthEightLowFamily1Batch77
import DepthEightLowFamily1Batch78
import DepthEightLowFamily1Batch79
import DepthEightLowFamily1Batch80
import DepthEightLowFamily1Batch81
import DepthEightLowFamily1Batch82
import DepthEightLowFamily1Batch83
import DepthEightLowFamily1Batch84
import DepthEightLowFamily1Batch85
import DepthEightLowFamily1Batch86
import DepthEightLowFamily1Batch87
import DepthEightLowFamily1Batch88
import DepthEightLowFamily1Batch89
import DepthEightLowFamily1Batch90
import DepthEightLowFamily1Batch91
import DepthEightLowFamily1Batch92
import DepthEightLowFamily1Batch93
import DepthEightLowFamily1Batch94
import DepthEightLowFamily1Batch95
import DepthEightLowFamily1Batch96
import DepthEightLowFamily1Batch97
import DepthEightLowFamily1Batch98
import DepthEightLowFamily1Batch99
import DepthEightLowFamily1Batch100
import DepthEightLowFamily1Batch101
import DepthEightLowFamily1Batch102
import DepthEightLowFamily1Batch103
import DepthEightLowFamily1Batch104
import DepthEightLowFamily1Batch105
import DepthEightLowFamily1Batch106
import DepthEightLowFamily1Batch107
import DepthEightLowFamily1Batch108
import DepthEightLowFamily1Batch109
import DepthEightLowFamily1Batch110
import DepthEightLowFamily1Batch111
import DepthEightLowFamily1Batch112
import DepthEightLowFamily1Batch113
import DepthEightLowFamily1Batch114
import DepthEightLowFamily1Batch115
import DepthEightLowFamily1Batch116
import DepthEightLowFamily1Batch117
import DepthEightLowFamily1Batch118
import DepthEightLowFamily1Batch119
import DepthEightLowFamily1Batch120

namespace OMA.S_oeis_a383586

private theorem appendLowChecks (start left right : ℕ)
    (first : (List.range' start left).all eightLowNodeChecked1 = true)
    (second : (List.range' (start + left) right).all eightLowNodeChecked1 = true) :
    (List.range' start (left + right)).all eightLowNodeChecked1 = true := by
  simp only [← List.range'_append_1, List.all_append, first, second, Bool.and_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allLowChecks : (List.range' 0 3850).all eightLowNodeChecked1 = true :=
  (appendLowChecks 0 1924 1926
    (appendLowChecks 0 960 964
      (appendLowChecks 0 480 480
        (appendLowChecks 0 240 240
          (appendLowChecks 0 120 120
            (appendLowChecks 0 60 60
              (appendLowChecks 0 28 32
                (appendLowChecks 0 12 16
                  (appendLowChecks 0 4 8
                    eightLowFamily1Checked0
                    (appendLowChecks 4 4 4
                      eightLowFamily1Checked4
                      eightLowFamily1Checked8))
                  (appendLowChecks 12 8 8
                    (appendLowChecks 12 4 4
                      eightLowFamily1Checked12
                      eightLowFamily1Checked16)
                    (appendLowChecks 20 4 4
                      eightLowFamily1Checked20
                      eightLowFamily1Checked24)))
                (appendLowChecks 28 16 16
                  (appendLowChecks 28 8 8
                    (appendLowChecks 28 4 4
                      eightLowFamily1Checked28
                      eightLowFamily1Checked32)
                    (appendLowChecks 36 4 4
                      eightLowFamily1Checked36
                      eightLowFamily1Checked40))
                  (appendLowChecks 44 8 8
                    (appendLowChecks 44 4 4
                      eightLowFamily1Checked44
                      eightLowFamily1Checked48)
                    (appendLowChecks 52 4 4
                      eightLowFamily1Checked52
                      eightLowFamily1Checked56))))
              (appendLowChecks 60 28 32
                (appendLowChecks 60 12 16
                  (appendLowChecks 60 4 8
                    eightLowFamily1Checked60
                    (appendLowChecks 64 4 4
                      eightLowFamily1Checked64
                      eightLowFamily1Checked68))
                  (appendLowChecks 72 8 8
                    (appendLowChecks 72 4 4
                      eightLowFamily1Checked72
                      eightLowFamily1Checked76)
                    (appendLowChecks 80 4 4
                      eightLowFamily1Checked80
                      eightLowFamily1Checked84)))
                (appendLowChecks 88 16 16
                  (appendLowChecks 88 8 8
                    (appendLowChecks 88 4 4
                      eightLowFamily1Checked88
                      eightLowFamily1Checked92)
                    (appendLowChecks 96 4 4
                      eightLowFamily1Checked96
                      eightLowFamily1Checked100))
                  (appendLowChecks 104 8 8
                    (appendLowChecks 104 4 4
                      eightLowFamily1Checked104
                      eightLowFamily1Checked108)
                    (appendLowChecks 112 4 4
                      eightLowFamily1Checked112
                      eightLowFamily1Checked116)))))
            (appendLowChecks 120 60 60
              (appendLowChecks 120 28 32
                (appendLowChecks 120 12 16
                  (appendLowChecks 120 4 8
                    eightLowFamily1Checked120
                    (appendLowChecks 124 4 4
                      eightLowFamily1Checked124
                      eightLowFamily1Checked128))
                  (appendLowChecks 132 8 8
                    (appendLowChecks 132 4 4
                      eightLowFamily1Checked132
                      eightLowFamily1Checked136)
                    (appendLowChecks 140 4 4
                      eightLowFamily1Checked140
                      eightLowFamily1Checked144)))
                (appendLowChecks 148 16 16
                  (appendLowChecks 148 8 8
                    (appendLowChecks 148 4 4
                      eightLowFamily1Checked148
                      eightLowFamily1Checked152)
                    (appendLowChecks 156 4 4
                      eightLowFamily1Checked156
                      eightLowFamily1Checked160))
                  (appendLowChecks 164 8 8
                    (appendLowChecks 164 4 4
                      eightLowFamily1Checked164
                      eightLowFamily1Checked168)
                    (appendLowChecks 172 4 4
                      eightLowFamily1Checked172
                      eightLowFamily1Checked176))))
              (appendLowChecks 180 28 32
                (appendLowChecks 180 12 16
                  (appendLowChecks 180 4 8
                    eightLowFamily1Checked180
                    (appendLowChecks 184 4 4
                      eightLowFamily1Checked184
                      eightLowFamily1Checked188))
                  (appendLowChecks 192 8 8
                    (appendLowChecks 192 4 4
                      eightLowFamily1Checked192
                      eightLowFamily1Checked196)
                    (appendLowChecks 200 4 4
                      eightLowFamily1Checked200
                      eightLowFamily1Checked204)))
                (appendLowChecks 208 16 16
                  (appendLowChecks 208 8 8
                    (appendLowChecks 208 4 4
                      eightLowFamily1Checked208
                      eightLowFamily1Checked212)
                    (appendLowChecks 216 4 4
                      eightLowFamily1Checked216
                      eightLowFamily1Checked220))
                  (appendLowChecks 224 8 8
                    (appendLowChecks 224 4 4
                      eightLowFamily1Checked224
                      eightLowFamily1Checked228)
                    (appendLowChecks 232 4 4
                      eightLowFamily1Checked232
                      eightLowFamily1Checked236))))))
          (appendLowChecks 240 120 120
            (appendLowChecks 240 60 60
              (appendLowChecks 240 28 32
                (appendLowChecks 240 12 16
                  (appendLowChecks 240 4 8
                    eightLowFamily1Checked240
                    (appendLowChecks 244 4 4
                      eightLowFamily1Checked244
                      eightLowFamily1Checked248))
                  (appendLowChecks 252 8 8
                    (appendLowChecks 252 4 4
                      eightLowFamily1Checked252
                      eightLowFamily1Checked256)
                    (appendLowChecks 260 4 4
                      eightLowFamily1Checked260
                      eightLowFamily1Checked264)))
                (appendLowChecks 268 16 16
                  (appendLowChecks 268 8 8
                    (appendLowChecks 268 4 4
                      eightLowFamily1Checked268
                      eightLowFamily1Checked272)
                    (appendLowChecks 276 4 4
                      eightLowFamily1Checked276
                      eightLowFamily1Checked280))
                  (appendLowChecks 284 8 8
                    (appendLowChecks 284 4 4
                      eightLowFamily1Checked284
                      eightLowFamily1Checked288)
                    (appendLowChecks 292 4 4
                      eightLowFamily1Checked292
                      eightLowFamily1Checked296))))
              (appendLowChecks 300 28 32
                (appendLowChecks 300 12 16
                  (appendLowChecks 300 4 8
                    eightLowFamily1Checked300
                    (appendLowChecks 304 4 4
                      eightLowFamily1Checked304
                      eightLowFamily1Checked308))
                  (appendLowChecks 312 8 8
                    (appendLowChecks 312 4 4
                      eightLowFamily1Checked312
                      eightLowFamily1Checked316)
                    (appendLowChecks 320 4 4
                      eightLowFamily1Checked320
                      eightLowFamily1Checked324)))
                (appendLowChecks 328 16 16
                  (appendLowChecks 328 8 8
                    (appendLowChecks 328 4 4
                      eightLowFamily1Checked328
                      eightLowFamily1Checked332)
                    (appendLowChecks 336 4 4
                      eightLowFamily1Checked336
                      eightLowFamily1Checked340))
                  (appendLowChecks 344 8 8
                    (appendLowChecks 344 4 4
                      eightLowFamily1Checked344
                      eightLowFamily1Checked348)
                    (appendLowChecks 352 4 4
                      eightLowFamily1Checked352
                      eightLowFamily1Checked356)))))
            (appendLowChecks 360 60 60
              (appendLowChecks 360 28 32
                (appendLowChecks 360 12 16
                  (appendLowChecks 360 4 8
                    eightLowFamily1Checked360
                    (appendLowChecks 364 4 4
                      eightLowFamily1Checked364
                      eightLowFamily1Checked368))
                  (appendLowChecks 372 8 8
                    (appendLowChecks 372 4 4
                      eightLowFamily1Checked372
                      eightLowFamily1Checked376)
                    (appendLowChecks 380 4 4
                      eightLowFamily1Checked380
                      eightLowFamily1Checked384)))
                (appendLowChecks 388 16 16
                  (appendLowChecks 388 8 8
                    (appendLowChecks 388 4 4
                      eightLowFamily1Checked388
                      eightLowFamily1Checked392)
                    (appendLowChecks 396 4 4
                      eightLowFamily1Checked396
                      eightLowFamily1Checked400))
                  (appendLowChecks 404 8 8
                    (appendLowChecks 404 4 4
                      eightLowFamily1Checked404
                      eightLowFamily1Checked408)
                    (appendLowChecks 412 4 4
                      eightLowFamily1Checked412
                      eightLowFamily1Checked416))))
              (appendLowChecks 420 28 32
                (appendLowChecks 420 12 16
                  (appendLowChecks 420 4 8
                    eightLowFamily1Checked420
                    (appendLowChecks 424 4 4
                      eightLowFamily1Checked424
                      eightLowFamily1Checked428))
                  (appendLowChecks 432 8 8
                    (appendLowChecks 432 4 4
                      eightLowFamily1Checked432
                      eightLowFamily1Checked436)
                    (appendLowChecks 440 4 4
                      eightLowFamily1Checked440
                      eightLowFamily1Checked444)))
                (appendLowChecks 448 16 16
                  (appendLowChecks 448 8 8
                    (appendLowChecks 448 4 4
                      eightLowFamily1Checked448
                      eightLowFamily1Checked452)
                    (appendLowChecks 456 4 4
                      eightLowFamily1Checked456
                      eightLowFamily1Checked460))
                  (appendLowChecks 464 8 8
                    (appendLowChecks 464 4 4
                      eightLowFamily1Checked464
                      eightLowFamily1Checked468)
                    (appendLowChecks 472 4 4
                      eightLowFamily1Checked472
                      eightLowFamily1Checked476)))))))
        (appendLowChecks 480 240 240
          (appendLowChecks 480 120 120
            (appendLowChecks 480 60 60
              (appendLowChecks 480 28 32
                (appendLowChecks 480 12 16
                  (appendLowChecks 480 4 8
                    eightLowFamily1Checked480
                    (appendLowChecks 484 4 4
                      eightLowFamily1Checked484
                      eightLowFamily1Checked488))
                  (appendLowChecks 492 8 8
                    (appendLowChecks 492 4 4
                      eightLowFamily1Checked492
                      eightLowFamily1Checked496)
                    (appendLowChecks 500 4 4
                      eightLowFamily1Checked500
                      eightLowFamily1Checked504)))
                (appendLowChecks 508 16 16
                  (appendLowChecks 508 8 8
                    (appendLowChecks 508 4 4
                      eightLowFamily1Checked508
                      eightLowFamily1Checked512)
                    (appendLowChecks 516 4 4
                      eightLowFamily1Checked516
                      eightLowFamily1Checked520))
                  (appendLowChecks 524 8 8
                    (appendLowChecks 524 4 4
                      eightLowFamily1Checked524
                      eightLowFamily1Checked528)
                    (appendLowChecks 532 4 4
                      eightLowFamily1Checked532
                      eightLowFamily1Checked536))))
              (appendLowChecks 540 28 32
                (appendLowChecks 540 12 16
                  (appendLowChecks 540 4 8
                    eightLowFamily1Checked540
                    (appendLowChecks 544 4 4
                      eightLowFamily1Checked544
                      eightLowFamily1Checked548))
                  (appendLowChecks 552 8 8
                    (appendLowChecks 552 4 4
                      eightLowFamily1Checked552
                      eightLowFamily1Checked556)
                    (appendLowChecks 560 4 4
                      eightLowFamily1Checked560
                      eightLowFamily1Checked564)))
                (appendLowChecks 568 16 16
                  (appendLowChecks 568 8 8
                    (appendLowChecks 568 4 4
                      eightLowFamily1Checked568
                      eightLowFamily1Checked572)
                    (appendLowChecks 576 4 4
                      eightLowFamily1Checked576
                      eightLowFamily1Checked580))
                  (appendLowChecks 584 8 8
                    (appendLowChecks 584 4 4
                      eightLowFamily1Checked584
                      eightLowFamily1Checked588)
                    (appendLowChecks 592 4 4
                      eightLowFamily1Checked592
                      eightLowFamily1Checked596)))))
            (appendLowChecks 600 60 60
              (appendLowChecks 600 28 32
                (appendLowChecks 600 12 16
                  (appendLowChecks 600 4 8
                    eightLowFamily1Checked600
                    (appendLowChecks 604 4 4
                      eightLowFamily1Checked604
                      eightLowFamily1Checked608))
                  (appendLowChecks 612 8 8
                    (appendLowChecks 612 4 4
                      eightLowFamily1Checked612
                      eightLowFamily1Checked616)
                    (appendLowChecks 620 4 4
                      eightLowFamily1Checked620
                      eightLowFamily1Checked624)))
                (appendLowChecks 628 16 16
                  (appendLowChecks 628 8 8
                    (appendLowChecks 628 4 4
                      eightLowFamily1Checked628
                      eightLowFamily1Checked632)
                    (appendLowChecks 636 4 4
                      eightLowFamily1Checked636
                      eightLowFamily1Checked640))
                  (appendLowChecks 644 8 8
                    (appendLowChecks 644 4 4
                      eightLowFamily1Checked644
                      eightLowFamily1Checked648)
                    (appendLowChecks 652 4 4
                      eightLowFamily1Checked652
                      eightLowFamily1Checked656))))
              (appendLowChecks 660 28 32
                (appendLowChecks 660 12 16
                  (appendLowChecks 660 4 8
                    eightLowFamily1Checked660
                    (appendLowChecks 664 4 4
                      eightLowFamily1Checked664
                      eightLowFamily1Checked668))
                  (appendLowChecks 672 8 8
                    (appendLowChecks 672 4 4
                      eightLowFamily1Checked672
                      eightLowFamily1Checked676)
                    (appendLowChecks 680 4 4
                      eightLowFamily1Checked680
                      eightLowFamily1Checked684)))
                (appendLowChecks 688 16 16
                  (appendLowChecks 688 8 8
                    (appendLowChecks 688 4 4
                      eightLowFamily1Checked688
                      eightLowFamily1Checked692)
                    (appendLowChecks 696 4 4
                      eightLowFamily1Checked696
                      eightLowFamily1Checked700))
                  (appendLowChecks 704 8 8
                    (appendLowChecks 704 4 4
                      eightLowFamily1Checked704
                      eightLowFamily1Checked708)
                    (appendLowChecks 712 4 4
                      eightLowFamily1Checked712
                      eightLowFamily1Checked716))))))
          (appendLowChecks 720 120 120
            (appendLowChecks 720 60 60
              (appendLowChecks 720 28 32
                (appendLowChecks 720 12 16
                  (appendLowChecks 720 4 8
                    eightLowFamily1Checked720
                    (appendLowChecks 724 4 4
                      eightLowFamily1Checked724
                      eightLowFamily1Checked728))
                  (appendLowChecks 732 8 8
                    (appendLowChecks 732 4 4
                      eightLowFamily1Checked732
                      eightLowFamily1Checked736)
                    (appendLowChecks 740 4 4
                      eightLowFamily1Checked740
                      eightLowFamily1Checked744)))
                (appendLowChecks 748 16 16
                  (appendLowChecks 748 8 8
                    (appendLowChecks 748 4 4
                      eightLowFamily1Checked748
                      eightLowFamily1Checked752)
                    (appendLowChecks 756 4 4
                      eightLowFamily1Checked756
                      eightLowFamily1Checked760))
                  (appendLowChecks 764 8 8
                    (appendLowChecks 764 4 4
                      eightLowFamily1Checked764
                      eightLowFamily1Checked768)
                    (appendLowChecks 772 4 4
                      eightLowFamily1Checked772
                      eightLowFamily1Checked776))))
              (appendLowChecks 780 28 32
                (appendLowChecks 780 12 16
                  (appendLowChecks 780 4 8
                    eightLowFamily1Checked780
                    (appendLowChecks 784 4 4
                      eightLowFamily1Checked784
                      eightLowFamily1Checked788))
                  (appendLowChecks 792 8 8
                    (appendLowChecks 792 4 4
                      eightLowFamily1Checked792
                      eightLowFamily1Checked796)
                    (appendLowChecks 800 4 4
                      eightLowFamily1Checked800
                      eightLowFamily1Checked804)))
                (appendLowChecks 808 16 16
                  (appendLowChecks 808 8 8
                    (appendLowChecks 808 4 4
                      eightLowFamily1Checked808
                      eightLowFamily1Checked812)
                    (appendLowChecks 816 4 4
                      eightLowFamily1Checked816
                      eightLowFamily1Checked820))
                  (appendLowChecks 824 8 8
                    (appendLowChecks 824 4 4
                      eightLowFamily1Checked824
                      eightLowFamily1Checked828)
                    (appendLowChecks 832 4 4
                      eightLowFamily1Checked832
                      eightLowFamily1Checked836)))))
            (appendLowChecks 840 60 60
              (appendLowChecks 840 28 32
                (appendLowChecks 840 12 16
                  (appendLowChecks 840 4 8
                    eightLowFamily1Checked840
                    (appendLowChecks 844 4 4
                      eightLowFamily1Checked844
                      eightLowFamily1Checked848))
                  (appendLowChecks 852 8 8
                    (appendLowChecks 852 4 4
                      eightLowFamily1Checked852
                      eightLowFamily1Checked856)
                    (appendLowChecks 860 4 4
                      eightLowFamily1Checked860
                      eightLowFamily1Checked864)))
                (appendLowChecks 868 16 16
                  (appendLowChecks 868 8 8
                    (appendLowChecks 868 4 4
                      eightLowFamily1Checked868
                      eightLowFamily1Checked872)
                    (appendLowChecks 876 4 4
                      eightLowFamily1Checked876
                      eightLowFamily1Checked880))
                  (appendLowChecks 884 8 8
                    (appendLowChecks 884 4 4
                      eightLowFamily1Checked884
                      eightLowFamily1Checked888)
                    (appendLowChecks 892 4 4
                      eightLowFamily1Checked892
                      eightLowFamily1Checked896))))
              (appendLowChecks 900 28 32
                (appendLowChecks 900 12 16
                  (appendLowChecks 900 4 8
                    eightLowFamily1Checked900
                    (appendLowChecks 904 4 4
                      eightLowFamily1Checked904
                      eightLowFamily1Checked908))
                  (appendLowChecks 912 8 8
                    (appendLowChecks 912 4 4
                      eightLowFamily1Checked912
                      eightLowFamily1Checked916)
                    (appendLowChecks 920 4 4
                      eightLowFamily1Checked920
                      eightLowFamily1Checked924)))
                (appendLowChecks 928 16 16
                  (appendLowChecks 928 8 8
                    (appendLowChecks 928 4 4
                      eightLowFamily1Checked928
                      eightLowFamily1Checked932)
                    (appendLowChecks 936 4 4
                      eightLowFamily1Checked936
                      eightLowFamily1Checked940))
                  (appendLowChecks 944 8 8
                    (appendLowChecks 944 4 4
                      eightLowFamily1Checked944
                      eightLowFamily1Checked948)
                    (appendLowChecks 952 4 4
                      eightLowFamily1Checked952
                      eightLowFamily1Checked956))))))))
      (appendLowChecks 960 480 484
        (appendLowChecks 960 240 240
          (appendLowChecks 960 120 120
            (appendLowChecks 960 60 60
              (appendLowChecks 960 28 32
                (appendLowChecks 960 12 16
                  (appendLowChecks 960 4 8
                    eightLowFamily1Checked960
                    (appendLowChecks 964 4 4
                      eightLowFamily1Checked964
                      eightLowFamily1Checked968))
                  (appendLowChecks 972 8 8
                    (appendLowChecks 972 4 4
                      eightLowFamily1Checked972
                      eightLowFamily1Checked976)
                    (appendLowChecks 980 4 4
                      eightLowFamily1Checked980
                      eightLowFamily1Checked984)))
                (appendLowChecks 988 16 16
                  (appendLowChecks 988 8 8
                    (appendLowChecks 988 4 4
                      eightLowFamily1Checked988
                      eightLowFamily1Checked992)
                    (appendLowChecks 996 4 4
                      eightLowFamily1Checked996
                      eightLowFamily1Checked1000))
                  (appendLowChecks 1004 8 8
                    (appendLowChecks 1004 4 4
                      eightLowFamily1Checked1004
                      eightLowFamily1Checked1008)
                    (appendLowChecks 1012 4 4
                      eightLowFamily1Checked1012
                      eightLowFamily1Checked1016))))
              (appendLowChecks 1020 28 32
                (appendLowChecks 1020 12 16
                  (appendLowChecks 1020 4 8
                    eightLowFamily1Checked1020
                    (appendLowChecks 1024 4 4
                      eightLowFamily1Checked1024
                      eightLowFamily1Checked1028))
                  (appendLowChecks 1032 8 8
                    (appendLowChecks 1032 4 4
                      eightLowFamily1Checked1032
                      eightLowFamily1Checked1036)
                    (appendLowChecks 1040 4 4
                      eightLowFamily1Checked1040
                      eightLowFamily1Checked1044)))
                (appendLowChecks 1048 16 16
                  (appendLowChecks 1048 8 8
                    (appendLowChecks 1048 4 4
                      eightLowFamily1Checked1048
                      eightLowFamily1Checked1052)
                    (appendLowChecks 1056 4 4
                      eightLowFamily1Checked1056
                      eightLowFamily1Checked1060))
                  (appendLowChecks 1064 8 8
                    (appendLowChecks 1064 4 4
                      eightLowFamily1Checked1064
                      eightLowFamily1Checked1068)
                    (appendLowChecks 1072 4 4
                      eightLowFamily1Checked1072
                      eightLowFamily1Checked1076)))))
            (appendLowChecks 1080 60 60
              (appendLowChecks 1080 28 32
                (appendLowChecks 1080 12 16
                  (appendLowChecks 1080 4 8
                    eightLowFamily1Checked1080
                    (appendLowChecks 1084 4 4
                      eightLowFamily1Checked1084
                      eightLowFamily1Checked1088))
                  (appendLowChecks 1092 8 8
                    (appendLowChecks 1092 4 4
                      eightLowFamily1Checked1092
                      eightLowFamily1Checked1096)
                    (appendLowChecks 1100 4 4
                      eightLowFamily1Checked1100
                      eightLowFamily1Checked1104)))
                (appendLowChecks 1108 16 16
                  (appendLowChecks 1108 8 8
                    (appendLowChecks 1108 4 4
                      eightLowFamily1Checked1108
                      eightLowFamily1Checked1112)
                    (appendLowChecks 1116 4 4
                      eightLowFamily1Checked1116
                      eightLowFamily1Checked1120))
                  (appendLowChecks 1124 8 8
                    (appendLowChecks 1124 4 4
                      eightLowFamily1Checked1124
                      eightLowFamily1Checked1128)
                    (appendLowChecks 1132 4 4
                      eightLowFamily1Checked1132
                      eightLowFamily1Checked1136))))
              (appendLowChecks 1140 28 32
                (appendLowChecks 1140 12 16
                  (appendLowChecks 1140 4 8
                    eightLowFamily1Checked1140
                    (appendLowChecks 1144 4 4
                      eightLowFamily1Checked1144
                      eightLowFamily1Checked1148))
                  (appendLowChecks 1152 8 8
                    (appendLowChecks 1152 4 4
                      eightLowFamily1Checked1152
                      eightLowFamily1Checked1156)
                    (appendLowChecks 1160 4 4
                      eightLowFamily1Checked1160
                      eightLowFamily1Checked1164)))
                (appendLowChecks 1168 16 16
                  (appendLowChecks 1168 8 8
                    (appendLowChecks 1168 4 4
                      eightLowFamily1Checked1168
                      eightLowFamily1Checked1172)
                    (appendLowChecks 1176 4 4
                      eightLowFamily1Checked1176
                      eightLowFamily1Checked1180))
                  (appendLowChecks 1184 8 8
                    (appendLowChecks 1184 4 4
                      eightLowFamily1Checked1184
                      eightLowFamily1Checked1188)
                    (appendLowChecks 1192 4 4
                      eightLowFamily1Checked1192
                      eightLowFamily1Checked1196))))))
          (appendLowChecks 1200 120 120
            (appendLowChecks 1200 60 60
              (appendLowChecks 1200 28 32
                (appendLowChecks 1200 12 16
                  (appendLowChecks 1200 4 8
                    eightLowFamily1Checked1200
                    (appendLowChecks 1204 4 4
                      eightLowFamily1Checked1204
                      eightLowFamily1Checked1208))
                  (appendLowChecks 1212 8 8
                    (appendLowChecks 1212 4 4
                      eightLowFamily1Checked1212
                      eightLowFamily1Checked1216)
                    (appendLowChecks 1220 4 4
                      eightLowFamily1Checked1220
                      eightLowFamily1Checked1224)))
                (appendLowChecks 1228 16 16
                  (appendLowChecks 1228 8 8
                    (appendLowChecks 1228 4 4
                      eightLowFamily1Checked1228
                      eightLowFamily1Checked1232)
                    (appendLowChecks 1236 4 4
                      eightLowFamily1Checked1236
                      eightLowFamily1Checked1240))
                  (appendLowChecks 1244 8 8
                    (appendLowChecks 1244 4 4
                      eightLowFamily1Checked1244
                      eightLowFamily1Checked1248)
                    (appendLowChecks 1252 4 4
                      eightLowFamily1Checked1252
                      eightLowFamily1Checked1256))))
              (appendLowChecks 1260 28 32
                (appendLowChecks 1260 12 16
                  (appendLowChecks 1260 4 8
                    eightLowFamily1Checked1260
                    (appendLowChecks 1264 4 4
                      eightLowFamily1Checked1264
                      eightLowFamily1Checked1268))
                  (appendLowChecks 1272 8 8
                    (appendLowChecks 1272 4 4
                      eightLowFamily1Checked1272
                      eightLowFamily1Checked1276)
                    (appendLowChecks 1280 4 4
                      eightLowFamily1Checked1280
                      eightLowFamily1Checked1284)))
                (appendLowChecks 1288 16 16
                  (appendLowChecks 1288 8 8
                    (appendLowChecks 1288 4 4
                      eightLowFamily1Checked1288
                      eightLowFamily1Checked1292)
                    (appendLowChecks 1296 4 4
                      eightLowFamily1Checked1296
                      eightLowFamily1Checked1300))
                  (appendLowChecks 1304 8 8
                    (appendLowChecks 1304 4 4
                      eightLowFamily1Checked1304
                      eightLowFamily1Checked1308)
                    (appendLowChecks 1312 4 4
                      eightLowFamily1Checked1312
                      eightLowFamily1Checked1316)))))
            (appendLowChecks 1320 60 60
              (appendLowChecks 1320 28 32
                (appendLowChecks 1320 12 16
                  (appendLowChecks 1320 4 8
                    eightLowFamily1Checked1320
                    (appendLowChecks 1324 4 4
                      eightLowFamily1Checked1324
                      eightLowFamily1Checked1328))
                  (appendLowChecks 1332 8 8
                    (appendLowChecks 1332 4 4
                      eightLowFamily1Checked1332
                      eightLowFamily1Checked1336)
                    (appendLowChecks 1340 4 4
                      eightLowFamily1Checked1340
                      eightLowFamily1Checked1344)))
                (appendLowChecks 1348 16 16
                  (appendLowChecks 1348 8 8
                    (appendLowChecks 1348 4 4
                      eightLowFamily1Checked1348
                      eightLowFamily1Checked1352)
                    (appendLowChecks 1356 4 4
                      eightLowFamily1Checked1356
                      eightLowFamily1Checked1360))
                  (appendLowChecks 1364 8 8
                    (appendLowChecks 1364 4 4
                      eightLowFamily1Checked1364
                      eightLowFamily1Checked1368)
                    (appendLowChecks 1372 4 4
                      eightLowFamily1Checked1372
                      eightLowFamily1Checked1376))))
              (appendLowChecks 1380 28 32
                (appendLowChecks 1380 12 16
                  (appendLowChecks 1380 4 8
                    eightLowFamily1Checked1380
                    (appendLowChecks 1384 4 4
                      eightLowFamily1Checked1384
                      eightLowFamily1Checked1388))
                  (appendLowChecks 1392 8 8
                    (appendLowChecks 1392 4 4
                      eightLowFamily1Checked1392
                      eightLowFamily1Checked1396)
                    (appendLowChecks 1400 4 4
                      eightLowFamily1Checked1400
                      eightLowFamily1Checked1404)))
                (appendLowChecks 1408 16 16
                  (appendLowChecks 1408 8 8
                    (appendLowChecks 1408 4 4
                      eightLowFamily1Checked1408
                      eightLowFamily1Checked1412)
                    (appendLowChecks 1416 4 4
                      eightLowFamily1Checked1416
                      eightLowFamily1Checked1420))
                  (appendLowChecks 1424 8 8
                    (appendLowChecks 1424 4 4
                      eightLowFamily1Checked1424
                      eightLowFamily1Checked1428)
                    (appendLowChecks 1432 4 4
                      eightLowFamily1Checked1432
                      eightLowFamily1Checked1436)))))))
        (appendLowChecks 1440 240 244
          (appendLowChecks 1440 120 120
            (appendLowChecks 1440 60 60
              (appendLowChecks 1440 28 32
                (appendLowChecks 1440 12 16
                  (appendLowChecks 1440 4 8
                    eightLowFamily1Checked1440
                    (appendLowChecks 1444 4 4
                      eightLowFamily1Checked1444
                      eightLowFamily1Checked1448))
                  (appendLowChecks 1452 8 8
                    (appendLowChecks 1452 4 4
                      eightLowFamily1Checked1452
                      eightLowFamily1Checked1456)
                    (appendLowChecks 1460 4 4
                      eightLowFamily1Checked1460
                      eightLowFamily1Checked1464)))
                (appendLowChecks 1468 16 16
                  (appendLowChecks 1468 8 8
                    (appendLowChecks 1468 4 4
                      eightLowFamily1Checked1468
                      eightLowFamily1Checked1472)
                    (appendLowChecks 1476 4 4
                      eightLowFamily1Checked1476
                      eightLowFamily1Checked1480))
                  (appendLowChecks 1484 8 8
                    (appendLowChecks 1484 4 4
                      eightLowFamily1Checked1484
                      eightLowFamily1Checked1488)
                    (appendLowChecks 1492 4 4
                      eightLowFamily1Checked1492
                      eightLowFamily1Checked1496))))
              (appendLowChecks 1500 28 32
                (appendLowChecks 1500 12 16
                  (appendLowChecks 1500 4 8
                    eightLowFamily1Checked1500
                    (appendLowChecks 1504 4 4
                      eightLowFamily1Checked1504
                      eightLowFamily1Checked1508))
                  (appendLowChecks 1512 8 8
                    (appendLowChecks 1512 4 4
                      eightLowFamily1Checked1512
                      eightLowFamily1Checked1516)
                    (appendLowChecks 1520 4 4
                      eightLowFamily1Checked1520
                      eightLowFamily1Checked1524)))
                (appendLowChecks 1528 16 16
                  (appendLowChecks 1528 8 8
                    (appendLowChecks 1528 4 4
                      eightLowFamily1Checked1528
                      eightLowFamily1Checked1532)
                    (appendLowChecks 1536 4 4
                      eightLowFamily1Checked1536
                      eightLowFamily1Checked1540))
                  (appendLowChecks 1544 8 8
                    (appendLowChecks 1544 4 4
                      eightLowFamily1Checked1544
                      eightLowFamily1Checked1548)
                    (appendLowChecks 1552 4 4
                      eightLowFamily1Checked1552
                      eightLowFamily1Checked1556)))))
            (appendLowChecks 1560 60 60
              (appendLowChecks 1560 28 32
                (appendLowChecks 1560 12 16
                  (appendLowChecks 1560 4 8
                    eightLowFamily1Checked1560
                    (appendLowChecks 1564 4 4
                      eightLowFamily1Checked1564
                      eightLowFamily1Checked1568))
                  (appendLowChecks 1572 8 8
                    (appendLowChecks 1572 4 4
                      eightLowFamily1Checked1572
                      eightLowFamily1Checked1576)
                    (appendLowChecks 1580 4 4
                      eightLowFamily1Checked1580
                      eightLowFamily1Checked1584)))
                (appendLowChecks 1588 16 16
                  (appendLowChecks 1588 8 8
                    (appendLowChecks 1588 4 4
                      eightLowFamily1Checked1588
                      eightLowFamily1Checked1592)
                    (appendLowChecks 1596 4 4
                      eightLowFamily1Checked1596
                      eightLowFamily1Checked1600))
                  (appendLowChecks 1604 8 8
                    (appendLowChecks 1604 4 4
                      eightLowFamily1Checked1604
                      eightLowFamily1Checked1608)
                    (appendLowChecks 1612 4 4
                      eightLowFamily1Checked1612
                      eightLowFamily1Checked1616))))
              (appendLowChecks 1620 28 32
                (appendLowChecks 1620 12 16
                  (appendLowChecks 1620 4 8
                    eightLowFamily1Checked1620
                    (appendLowChecks 1624 4 4
                      eightLowFamily1Checked1624
                      eightLowFamily1Checked1628))
                  (appendLowChecks 1632 8 8
                    (appendLowChecks 1632 4 4
                      eightLowFamily1Checked1632
                      eightLowFamily1Checked1636)
                    (appendLowChecks 1640 4 4
                      eightLowFamily1Checked1640
                      eightLowFamily1Checked1644)))
                (appendLowChecks 1648 16 16
                  (appendLowChecks 1648 8 8
                    (appendLowChecks 1648 4 4
                      eightLowFamily1Checked1648
                      eightLowFamily1Checked1652)
                    (appendLowChecks 1656 4 4
                      eightLowFamily1Checked1656
                      eightLowFamily1Checked1660))
                  (appendLowChecks 1664 8 8
                    (appendLowChecks 1664 4 4
                      eightLowFamily1Checked1664
                      eightLowFamily1Checked1668)
                    (appendLowChecks 1672 4 4
                      eightLowFamily1Checked1672
                      eightLowFamily1Checked1676))))))
          (appendLowChecks 1680 120 124
            (appendLowChecks 1680 60 60
              (appendLowChecks 1680 28 32
                (appendLowChecks 1680 12 16
                  (appendLowChecks 1680 4 8
                    eightLowFamily1Checked1680
                    (appendLowChecks 1684 4 4
                      eightLowFamily1Checked1684
                      eightLowFamily1Checked1688))
                  (appendLowChecks 1692 8 8
                    (appendLowChecks 1692 4 4
                      eightLowFamily1Checked1692
                      eightLowFamily1Checked1696)
                    (appendLowChecks 1700 4 4
                      eightLowFamily1Checked1700
                      eightLowFamily1Checked1704)))
                (appendLowChecks 1708 16 16
                  (appendLowChecks 1708 8 8
                    (appendLowChecks 1708 4 4
                      eightLowFamily1Checked1708
                      eightLowFamily1Checked1712)
                    (appendLowChecks 1716 4 4
                      eightLowFamily1Checked1716
                      eightLowFamily1Checked1720))
                  (appendLowChecks 1724 8 8
                    (appendLowChecks 1724 4 4
                      eightLowFamily1Checked1724
                      eightLowFamily1Checked1728)
                    (appendLowChecks 1732 4 4
                      eightLowFamily1Checked1732
                      eightLowFamily1Checked1736))))
              (appendLowChecks 1740 28 32
                (appendLowChecks 1740 12 16
                  (appendLowChecks 1740 4 8
                    eightLowFamily1Checked1740
                    (appendLowChecks 1744 4 4
                      eightLowFamily1Checked1744
                      eightLowFamily1Checked1748))
                  (appendLowChecks 1752 8 8
                    (appendLowChecks 1752 4 4
                      eightLowFamily1Checked1752
                      eightLowFamily1Checked1756)
                    (appendLowChecks 1760 4 4
                      eightLowFamily1Checked1760
                      eightLowFamily1Checked1764)))
                (appendLowChecks 1768 16 16
                  (appendLowChecks 1768 8 8
                    (appendLowChecks 1768 4 4
                      eightLowFamily1Checked1768
                      eightLowFamily1Checked1772)
                    (appendLowChecks 1776 4 4
                      eightLowFamily1Checked1776
                      eightLowFamily1Checked1780))
                  (appendLowChecks 1784 8 8
                    (appendLowChecks 1784 4 4
                      eightLowFamily1Checked1784
                      eightLowFamily1Checked1788)
                    (appendLowChecks 1792 4 4
                      eightLowFamily1Checked1792
                      eightLowFamily1Checked1796)))))
            (appendLowChecks 1800 60 64
              (appendLowChecks 1800 28 32
                (appendLowChecks 1800 12 16
                  (appendLowChecks 1800 4 8
                    eightLowFamily1Checked1800
                    (appendLowChecks 1804 4 4
                      eightLowFamily1Checked1804
                      eightLowFamily1Checked1808))
                  (appendLowChecks 1812 8 8
                    (appendLowChecks 1812 4 4
                      eightLowFamily1Checked1812
                      eightLowFamily1Checked1816)
                    (appendLowChecks 1820 4 4
                      eightLowFamily1Checked1820
                      eightLowFamily1Checked1824)))
                (appendLowChecks 1828 16 16
                  (appendLowChecks 1828 8 8
                    (appendLowChecks 1828 4 4
                      eightLowFamily1Checked1828
                      eightLowFamily1Checked1832)
                    (appendLowChecks 1836 4 4
                      eightLowFamily1Checked1836
                      eightLowFamily1Checked1840))
                  (appendLowChecks 1844 8 8
                    (appendLowChecks 1844 4 4
                      eightLowFamily1Checked1844
                      eightLowFamily1Checked1848)
                    (appendLowChecks 1852 4 4
                      eightLowFamily1Checked1852
                      eightLowFamily1Checked1856))))
              (appendLowChecks 1860 32 32
                (appendLowChecks 1860 16 16
                  (appendLowChecks 1860 8 8
                    (appendLowChecks 1860 4 4
                      eightLowFamily1Checked1860
                      eightLowFamily1Checked1864)
                    (appendLowChecks 1868 4 4
                      eightLowFamily1Checked1868
                      eightLowFamily1Checked1872))
                  (appendLowChecks 1876 8 8
                    (appendLowChecks 1876 4 4
                      eightLowFamily1Checked1876
                      eightLowFamily1Checked1880)
                    (appendLowChecks 1884 4 4
                      eightLowFamily1Checked1884
                      eightLowFamily1Checked1888)))
                (appendLowChecks 1892 16 16
                  (appendLowChecks 1892 8 8
                    (appendLowChecks 1892 4 4
                      eightLowFamily1Checked1892
                      eightLowFamily1Checked1896)
                    (appendLowChecks 1900 4 4
                      eightLowFamily1Checked1900
                      eightLowFamily1Checked1904))
                  (appendLowChecks 1908 8 8
                    (appendLowChecks 1908 4 4
                      eightLowFamily1Checked1908
                      eightLowFamily1Checked1912)
                    (appendLowChecks 1916 4 4
                      eightLowFamily1Checked1916
                      eightLowFamily1Checked1920)))))))))
    (appendLowChecks 1924 964 962
      (appendLowChecks 1924 480 484
        (appendLowChecks 1924 240 240
          (appendLowChecks 1924 120 120
            (appendLowChecks 1924 60 60
              (appendLowChecks 1924 28 32
                (appendLowChecks 1924 12 16
                  (appendLowChecks 1924 4 8
                    eightLowFamily1Checked1924
                    (appendLowChecks 1928 4 4
                      eightLowFamily1Checked1928
                      eightLowFamily1Checked1932))
                  (appendLowChecks 1936 8 8
                    (appendLowChecks 1936 4 4
                      eightLowFamily1Checked1936
                      eightLowFamily1Checked1940)
                    (appendLowChecks 1944 4 4
                      eightLowFamily1Checked1944
                      eightLowFamily1Checked1948)))
                (appendLowChecks 1952 16 16
                  (appendLowChecks 1952 8 8
                    (appendLowChecks 1952 4 4
                      eightLowFamily1Checked1952
                      eightLowFamily1Checked1956)
                    (appendLowChecks 1960 4 4
                      eightLowFamily1Checked1960
                      eightLowFamily1Checked1964))
                  (appendLowChecks 1968 8 8
                    (appendLowChecks 1968 4 4
                      eightLowFamily1Checked1968
                      eightLowFamily1Checked1972)
                    (appendLowChecks 1976 4 4
                      eightLowFamily1Checked1976
                      eightLowFamily1Checked1980))))
              (appendLowChecks 1984 28 32
                (appendLowChecks 1984 12 16
                  (appendLowChecks 1984 4 8
                    eightLowFamily1Checked1984
                    (appendLowChecks 1988 4 4
                      eightLowFamily1Checked1988
                      eightLowFamily1Checked1992))
                  (appendLowChecks 1996 8 8
                    (appendLowChecks 1996 4 4
                      eightLowFamily1Checked1996
                      eightLowFamily1Checked2000)
                    (appendLowChecks 2004 4 4
                      eightLowFamily1Checked2004
                      eightLowFamily1Checked2008)))
                (appendLowChecks 2012 16 16
                  (appendLowChecks 2012 8 8
                    (appendLowChecks 2012 4 4
                      eightLowFamily1Checked2012
                      eightLowFamily1Checked2016)
                    (appendLowChecks 2020 4 4
                      eightLowFamily1Checked2020
                      eightLowFamily1Checked2024))
                  (appendLowChecks 2028 8 8
                    (appendLowChecks 2028 4 4
                      eightLowFamily1Checked2028
                      eightLowFamily1Checked2032)
                    (appendLowChecks 2036 4 4
                      eightLowFamily1Checked2036
                      eightLowFamily1Checked2040)))))
            (appendLowChecks 2044 60 60
              (appendLowChecks 2044 28 32
                (appendLowChecks 2044 12 16
                  (appendLowChecks 2044 4 8
                    eightLowFamily1Checked2044
                    (appendLowChecks 2048 4 4
                      eightLowFamily1Checked2048
                      eightLowFamily1Checked2052))
                  (appendLowChecks 2056 8 8
                    (appendLowChecks 2056 4 4
                      eightLowFamily1Checked2056
                      eightLowFamily1Checked2060)
                    (appendLowChecks 2064 4 4
                      eightLowFamily1Checked2064
                      eightLowFamily1Checked2068)))
                (appendLowChecks 2072 16 16
                  (appendLowChecks 2072 8 8
                    (appendLowChecks 2072 4 4
                      eightLowFamily1Checked2072
                      eightLowFamily1Checked2076)
                    (appendLowChecks 2080 4 4
                      eightLowFamily1Checked2080
                      eightLowFamily1Checked2084))
                  (appendLowChecks 2088 8 8
                    (appendLowChecks 2088 4 4
                      eightLowFamily1Checked2088
                      eightLowFamily1Checked2092)
                    (appendLowChecks 2096 4 4
                      eightLowFamily1Checked2096
                      eightLowFamily1Checked2100))))
              (appendLowChecks 2104 28 32
                (appendLowChecks 2104 12 16
                  (appendLowChecks 2104 4 8
                    eightLowFamily1Checked2104
                    (appendLowChecks 2108 4 4
                      eightLowFamily1Checked2108
                      eightLowFamily1Checked2112))
                  (appendLowChecks 2116 8 8
                    (appendLowChecks 2116 4 4
                      eightLowFamily1Checked2116
                      eightLowFamily1Checked2120)
                    (appendLowChecks 2124 4 4
                      eightLowFamily1Checked2124
                      eightLowFamily1Checked2128)))
                (appendLowChecks 2132 16 16
                  (appendLowChecks 2132 8 8
                    (appendLowChecks 2132 4 4
                      eightLowFamily1Checked2132
                      eightLowFamily1Checked2136)
                    (appendLowChecks 2140 4 4
                      eightLowFamily1Checked2140
                      eightLowFamily1Checked2144))
                  (appendLowChecks 2148 8 8
                    (appendLowChecks 2148 4 4
                      eightLowFamily1Checked2148
                      eightLowFamily1Checked2152)
                    (appendLowChecks 2156 4 4
                      eightLowFamily1Checked2156
                      eightLowFamily1Checked2160))))))
          (appendLowChecks 2164 120 120
            (appendLowChecks 2164 60 60
              (appendLowChecks 2164 28 32
                (appendLowChecks 2164 12 16
                  (appendLowChecks 2164 4 8
                    eightLowFamily1Checked2164
                    (appendLowChecks 2168 4 4
                      eightLowFamily1Checked2168
                      eightLowFamily1Checked2172))
                  (appendLowChecks 2176 8 8
                    (appendLowChecks 2176 4 4
                      eightLowFamily1Checked2176
                      eightLowFamily1Checked2180)
                    (appendLowChecks 2184 4 4
                      eightLowFamily1Checked2184
                      eightLowFamily1Checked2188)))
                (appendLowChecks 2192 16 16
                  (appendLowChecks 2192 8 8
                    (appendLowChecks 2192 4 4
                      eightLowFamily1Checked2192
                      eightLowFamily1Checked2196)
                    (appendLowChecks 2200 4 4
                      eightLowFamily1Checked2200
                      eightLowFamily1Checked2204))
                  (appendLowChecks 2208 8 8
                    (appendLowChecks 2208 4 4
                      eightLowFamily1Checked2208
                      eightLowFamily1Checked2212)
                    (appendLowChecks 2216 4 4
                      eightLowFamily1Checked2216
                      eightLowFamily1Checked2220))))
              (appendLowChecks 2224 28 32
                (appendLowChecks 2224 12 16
                  (appendLowChecks 2224 4 8
                    eightLowFamily1Checked2224
                    (appendLowChecks 2228 4 4
                      eightLowFamily1Checked2228
                      eightLowFamily1Checked2232))
                  (appendLowChecks 2236 8 8
                    (appendLowChecks 2236 4 4
                      eightLowFamily1Checked2236
                      eightLowFamily1Checked2240)
                    (appendLowChecks 2244 4 4
                      eightLowFamily1Checked2244
                      eightLowFamily1Checked2248)))
                (appendLowChecks 2252 16 16
                  (appendLowChecks 2252 8 8
                    (appendLowChecks 2252 4 4
                      eightLowFamily1Checked2252
                      eightLowFamily1Checked2256)
                    (appendLowChecks 2260 4 4
                      eightLowFamily1Checked2260
                      eightLowFamily1Checked2264))
                  (appendLowChecks 2268 8 8
                    (appendLowChecks 2268 4 4
                      eightLowFamily1Checked2268
                      eightLowFamily1Checked2272)
                    (appendLowChecks 2276 4 4
                      eightLowFamily1Checked2276
                      eightLowFamily1Checked2280)))))
            (appendLowChecks 2284 60 60
              (appendLowChecks 2284 28 32
                (appendLowChecks 2284 12 16
                  (appendLowChecks 2284 4 8
                    eightLowFamily1Checked2284
                    (appendLowChecks 2288 4 4
                      eightLowFamily1Checked2288
                      eightLowFamily1Checked2292))
                  (appendLowChecks 2296 8 8
                    (appendLowChecks 2296 4 4
                      eightLowFamily1Checked2296
                      eightLowFamily1Checked2300)
                    (appendLowChecks 2304 4 4
                      eightLowFamily1Checked2304
                      eightLowFamily1Checked2308)))
                (appendLowChecks 2312 16 16
                  (appendLowChecks 2312 8 8
                    (appendLowChecks 2312 4 4
                      eightLowFamily1Checked2312
                      eightLowFamily1Checked2316)
                    (appendLowChecks 2320 4 4
                      eightLowFamily1Checked2320
                      eightLowFamily1Checked2324))
                  (appendLowChecks 2328 8 8
                    (appendLowChecks 2328 4 4
                      eightLowFamily1Checked2328
                      eightLowFamily1Checked2332)
                    (appendLowChecks 2336 4 4
                      eightLowFamily1Checked2336
                      eightLowFamily1Checked2340))))
              (appendLowChecks 2344 28 32
                (appendLowChecks 2344 12 16
                  (appendLowChecks 2344 4 8
                    eightLowFamily1Checked2344
                    (appendLowChecks 2348 4 4
                      eightLowFamily1Checked2348
                      eightLowFamily1Checked2352))
                  (appendLowChecks 2356 8 8
                    (appendLowChecks 2356 4 4
                      eightLowFamily1Checked2356
                      eightLowFamily1Checked2360)
                    (appendLowChecks 2364 4 4
                      eightLowFamily1Checked2364
                      eightLowFamily1Checked2368)))
                (appendLowChecks 2372 16 16
                  (appendLowChecks 2372 8 8
                    (appendLowChecks 2372 4 4
                      eightLowFamily1Checked2372
                      eightLowFamily1Checked2376)
                    (appendLowChecks 2380 4 4
                      eightLowFamily1Checked2380
                      eightLowFamily1Checked2384))
                  (appendLowChecks 2388 8 8
                    (appendLowChecks 2388 4 4
                      eightLowFamily1Checked2388
                      eightLowFamily1Checked2392)
                    (appendLowChecks 2396 4 4
                      eightLowFamily1Checked2396
                      eightLowFamily1Checked2400)))))))
        (appendLowChecks 2404 240 244
          (appendLowChecks 2404 120 120
            (appendLowChecks 2404 60 60
              (appendLowChecks 2404 28 32
                (appendLowChecks 2404 12 16
                  (appendLowChecks 2404 4 8
                    eightLowFamily1Checked2404
                    (appendLowChecks 2408 4 4
                      eightLowFamily1Checked2408
                      eightLowFamily1Checked2412))
                  (appendLowChecks 2416 8 8
                    (appendLowChecks 2416 4 4
                      eightLowFamily1Checked2416
                      eightLowFamily1Checked2420)
                    (appendLowChecks 2424 4 4
                      eightLowFamily1Checked2424
                      eightLowFamily1Checked2428)))
                (appendLowChecks 2432 16 16
                  (appendLowChecks 2432 8 8
                    (appendLowChecks 2432 4 4
                      eightLowFamily1Checked2432
                      eightLowFamily1Checked2436)
                    (appendLowChecks 2440 4 4
                      eightLowFamily1Checked2440
                      eightLowFamily1Checked2444))
                  (appendLowChecks 2448 8 8
                    (appendLowChecks 2448 4 4
                      eightLowFamily1Checked2448
                      eightLowFamily1Checked2452)
                    (appendLowChecks 2456 4 4
                      eightLowFamily1Checked2456
                      eightLowFamily1Checked2460))))
              (appendLowChecks 2464 28 32
                (appendLowChecks 2464 12 16
                  (appendLowChecks 2464 4 8
                    eightLowFamily1Checked2464
                    (appendLowChecks 2468 4 4
                      eightLowFamily1Checked2468
                      eightLowFamily1Checked2472))
                  (appendLowChecks 2476 8 8
                    (appendLowChecks 2476 4 4
                      eightLowFamily1Checked2476
                      eightLowFamily1Checked2480)
                    (appendLowChecks 2484 4 4
                      eightLowFamily1Checked2484
                      eightLowFamily1Checked2488)))
                (appendLowChecks 2492 16 16
                  (appendLowChecks 2492 8 8
                    (appendLowChecks 2492 4 4
                      eightLowFamily1Checked2492
                      eightLowFamily1Checked2496)
                    (appendLowChecks 2500 4 4
                      eightLowFamily1Checked2500
                      eightLowFamily1Checked2504))
                  (appendLowChecks 2508 8 8
                    (appendLowChecks 2508 4 4
                      eightLowFamily1Checked2508
                      eightLowFamily1Checked2512)
                    (appendLowChecks 2516 4 4
                      eightLowFamily1Checked2516
                      eightLowFamily1Checked2520)))))
            (appendLowChecks 2524 60 60
              (appendLowChecks 2524 28 32
                (appendLowChecks 2524 12 16
                  (appendLowChecks 2524 4 8
                    eightLowFamily1Checked2524
                    (appendLowChecks 2528 4 4
                      eightLowFamily1Checked2528
                      eightLowFamily1Checked2532))
                  (appendLowChecks 2536 8 8
                    (appendLowChecks 2536 4 4
                      eightLowFamily1Checked2536
                      eightLowFamily1Checked2540)
                    (appendLowChecks 2544 4 4
                      eightLowFamily1Checked2544
                      eightLowFamily1Checked2548)))
                (appendLowChecks 2552 16 16
                  (appendLowChecks 2552 8 8
                    (appendLowChecks 2552 4 4
                      eightLowFamily1Checked2552
                      eightLowFamily1Checked2556)
                    (appendLowChecks 2560 4 4
                      eightLowFamily1Checked2560
                      eightLowFamily1Checked2564))
                  (appendLowChecks 2568 8 8
                    (appendLowChecks 2568 4 4
                      eightLowFamily1Checked2568
                      eightLowFamily1Checked2572)
                    (appendLowChecks 2576 4 4
                      eightLowFamily1Checked2576
                      eightLowFamily1Checked2580))))
              (appendLowChecks 2584 28 32
                (appendLowChecks 2584 12 16
                  (appendLowChecks 2584 4 8
                    eightLowFamily1Checked2584
                    (appendLowChecks 2588 4 4
                      eightLowFamily1Checked2588
                      eightLowFamily1Checked2592))
                  (appendLowChecks 2596 8 8
                    (appendLowChecks 2596 4 4
                      eightLowFamily1Checked2596
                      eightLowFamily1Checked2600)
                    (appendLowChecks 2604 4 4
                      eightLowFamily1Checked2604
                      eightLowFamily1Checked2608)))
                (appendLowChecks 2612 16 16
                  (appendLowChecks 2612 8 8
                    (appendLowChecks 2612 4 4
                      eightLowFamily1Checked2612
                      eightLowFamily1Checked2616)
                    (appendLowChecks 2620 4 4
                      eightLowFamily1Checked2620
                      eightLowFamily1Checked2624))
                  (appendLowChecks 2628 8 8
                    (appendLowChecks 2628 4 4
                      eightLowFamily1Checked2628
                      eightLowFamily1Checked2632)
                    (appendLowChecks 2636 4 4
                      eightLowFamily1Checked2636
                      eightLowFamily1Checked2640))))))
          (appendLowChecks 2644 120 124
            (appendLowChecks 2644 60 60
              (appendLowChecks 2644 28 32
                (appendLowChecks 2644 12 16
                  (appendLowChecks 2644 4 8
                    eightLowFamily1Checked2644
                    (appendLowChecks 2648 4 4
                      eightLowFamily1Checked2648
                      eightLowFamily1Checked2652))
                  (appendLowChecks 2656 8 8
                    (appendLowChecks 2656 4 4
                      eightLowFamily1Checked2656
                      eightLowFamily1Checked2660)
                    (appendLowChecks 2664 4 4
                      eightLowFamily1Checked2664
                      eightLowFamily1Checked2668)))
                (appendLowChecks 2672 16 16
                  (appendLowChecks 2672 8 8
                    (appendLowChecks 2672 4 4
                      eightLowFamily1Checked2672
                      eightLowFamily1Checked2676)
                    (appendLowChecks 2680 4 4
                      eightLowFamily1Checked2680
                      eightLowFamily1Checked2684))
                  (appendLowChecks 2688 8 8
                    (appendLowChecks 2688 4 4
                      eightLowFamily1Checked2688
                      eightLowFamily1Checked2692)
                    (appendLowChecks 2696 4 4
                      eightLowFamily1Checked2696
                      eightLowFamily1Checked2700))))
              (appendLowChecks 2704 28 32
                (appendLowChecks 2704 12 16
                  (appendLowChecks 2704 4 8
                    eightLowFamily1Checked2704
                    (appendLowChecks 2708 4 4
                      eightLowFamily1Checked2708
                      eightLowFamily1Checked2712))
                  (appendLowChecks 2716 8 8
                    (appendLowChecks 2716 4 4
                      eightLowFamily1Checked2716
                      eightLowFamily1Checked2720)
                    (appendLowChecks 2724 4 4
                      eightLowFamily1Checked2724
                      eightLowFamily1Checked2728)))
                (appendLowChecks 2732 16 16
                  (appendLowChecks 2732 8 8
                    (appendLowChecks 2732 4 4
                      eightLowFamily1Checked2732
                      eightLowFamily1Checked2736)
                    (appendLowChecks 2740 4 4
                      eightLowFamily1Checked2740
                      eightLowFamily1Checked2744))
                  (appendLowChecks 2748 8 8
                    (appendLowChecks 2748 4 4
                      eightLowFamily1Checked2748
                      eightLowFamily1Checked2752)
                    (appendLowChecks 2756 4 4
                      eightLowFamily1Checked2756
                      eightLowFamily1Checked2760)))))
            (appendLowChecks 2764 60 64
              (appendLowChecks 2764 28 32
                (appendLowChecks 2764 12 16
                  (appendLowChecks 2764 4 8
                    eightLowFamily1Checked2764
                    (appendLowChecks 2768 4 4
                      eightLowFamily1Checked2768
                      eightLowFamily1Checked2772))
                  (appendLowChecks 2776 8 8
                    (appendLowChecks 2776 4 4
                      eightLowFamily1Checked2776
                      eightLowFamily1Checked2780)
                    (appendLowChecks 2784 4 4
                      eightLowFamily1Checked2784
                      eightLowFamily1Checked2788)))
                (appendLowChecks 2792 16 16
                  (appendLowChecks 2792 8 8
                    (appendLowChecks 2792 4 4
                      eightLowFamily1Checked2792
                      eightLowFamily1Checked2796)
                    (appendLowChecks 2800 4 4
                      eightLowFamily1Checked2800
                      eightLowFamily1Checked2804))
                  (appendLowChecks 2808 8 8
                    (appendLowChecks 2808 4 4
                      eightLowFamily1Checked2808
                      eightLowFamily1Checked2812)
                    (appendLowChecks 2816 4 4
                      eightLowFamily1Checked2816
                      eightLowFamily1Checked2820))))
              (appendLowChecks 2824 32 32
                (appendLowChecks 2824 16 16
                  (appendLowChecks 2824 8 8
                    (appendLowChecks 2824 4 4
                      eightLowFamily1Checked2824
                      eightLowFamily1Checked2828)
                    (appendLowChecks 2832 4 4
                      eightLowFamily1Checked2832
                      eightLowFamily1Checked2836))
                  (appendLowChecks 2840 8 8
                    (appendLowChecks 2840 4 4
                      eightLowFamily1Checked2840
                      eightLowFamily1Checked2844)
                    (appendLowChecks 2848 4 4
                      eightLowFamily1Checked2848
                      eightLowFamily1Checked2852)))
                (appendLowChecks 2856 16 16
                  (appendLowChecks 2856 8 8
                    (appendLowChecks 2856 4 4
                      eightLowFamily1Checked2856
                      eightLowFamily1Checked2860)
                    (appendLowChecks 2864 4 4
                      eightLowFamily1Checked2864
                      eightLowFamily1Checked2868))
                  (appendLowChecks 2872 8 8
                    (appendLowChecks 2872 4 4
                      eightLowFamily1Checked2872
                      eightLowFamily1Checked2876)
                    (appendLowChecks 2880 4 4
                      eightLowFamily1Checked2880
                      eightLowFamily1Checked2884))))))))
      (appendLowChecks 2888 480 482
        (appendLowChecks 2888 240 240
          (appendLowChecks 2888 120 120
            (appendLowChecks 2888 60 60
              (appendLowChecks 2888 28 32
                (appendLowChecks 2888 12 16
                  (appendLowChecks 2888 4 8
                    eightLowFamily1Checked2888
                    (appendLowChecks 2892 4 4
                      eightLowFamily1Checked2892
                      eightLowFamily1Checked2896))
                  (appendLowChecks 2900 8 8
                    (appendLowChecks 2900 4 4
                      eightLowFamily1Checked2900
                      eightLowFamily1Checked2904)
                    (appendLowChecks 2908 4 4
                      eightLowFamily1Checked2908
                      eightLowFamily1Checked2912)))
                (appendLowChecks 2916 16 16
                  (appendLowChecks 2916 8 8
                    (appendLowChecks 2916 4 4
                      eightLowFamily1Checked2916
                      eightLowFamily1Checked2920)
                    (appendLowChecks 2924 4 4
                      eightLowFamily1Checked2924
                      eightLowFamily1Checked2928))
                  (appendLowChecks 2932 8 8
                    (appendLowChecks 2932 4 4
                      eightLowFamily1Checked2932
                      eightLowFamily1Checked2936)
                    (appendLowChecks 2940 4 4
                      eightLowFamily1Checked2940
                      eightLowFamily1Checked2944))))
              (appendLowChecks 2948 28 32
                (appendLowChecks 2948 12 16
                  (appendLowChecks 2948 4 8
                    eightLowFamily1Checked2948
                    (appendLowChecks 2952 4 4
                      eightLowFamily1Checked2952
                      eightLowFamily1Checked2956))
                  (appendLowChecks 2960 8 8
                    (appendLowChecks 2960 4 4
                      eightLowFamily1Checked2960
                      eightLowFamily1Checked2964)
                    (appendLowChecks 2968 4 4
                      eightLowFamily1Checked2968
                      eightLowFamily1Checked2972)))
                (appendLowChecks 2976 16 16
                  (appendLowChecks 2976 8 8
                    (appendLowChecks 2976 4 4
                      eightLowFamily1Checked2976
                      eightLowFamily1Checked2980)
                    (appendLowChecks 2984 4 4
                      eightLowFamily1Checked2984
                      eightLowFamily1Checked2988))
                  (appendLowChecks 2992 8 8
                    (appendLowChecks 2992 4 4
                      eightLowFamily1Checked2992
                      eightLowFamily1Checked2996)
                    (appendLowChecks 3000 4 4
                      eightLowFamily1Checked3000
                      eightLowFamily1Checked3004)))))
            (appendLowChecks 3008 60 60
              (appendLowChecks 3008 28 32
                (appendLowChecks 3008 12 16
                  (appendLowChecks 3008 4 8
                    eightLowFamily1Checked3008
                    (appendLowChecks 3012 4 4
                      eightLowFamily1Checked3012
                      eightLowFamily1Checked3016))
                  (appendLowChecks 3020 8 8
                    (appendLowChecks 3020 4 4
                      eightLowFamily1Checked3020
                      eightLowFamily1Checked3024)
                    (appendLowChecks 3028 4 4
                      eightLowFamily1Checked3028
                      eightLowFamily1Checked3032)))
                (appendLowChecks 3036 16 16
                  (appendLowChecks 3036 8 8
                    (appendLowChecks 3036 4 4
                      eightLowFamily1Checked3036
                      eightLowFamily1Checked3040)
                    (appendLowChecks 3044 4 4
                      eightLowFamily1Checked3044
                      eightLowFamily1Checked3048))
                  (appendLowChecks 3052 8 8
                    (appendLowChecks 3052 4 4
                      eightLowFamily1Checked3052
                      eightLowFamily1Checked3056)
                    (appendLowChecks 3060 4 4
                      eightLowFamily1Checked3060
                      eightLowFamily1Checked3064))))
              (appendLowChecks 3068 28 32
                (appendLowChecks 3068 12 16
                  (appendLowChecks 3068 4 8
                    eightLowFamily1Checked3068
                    (appendLowChecks 3072 4 4
                      eightLowFamily1Checked3072
                      eightLowFamily1Checked3076))
                  (appendLowChecks 3080 8 8
                    (appendLowChecks 3080 4 4
                      eightLowFamily1Checked3080
                      eightLowFamily1Checked3084)
                    (appendLowChecks 3088 4 4
                      eightLowFamily1Checked3088
                      eightLowFamily1Checked3092)))
                (appendLowChecks 3096 16 16
                  (appendLowChecks 3096 8 8
                    (appendLowChecks 3096 4 4
                      eightLowFamily1Checked3096
                      eightLowFamily1Checked3100)
                    (appendLowChecks 3104 4 4
                      eightLowFamily1Checked3104
                      eightLowFamily1Checked3108))
                  (appendLowChecks 3112 8 8
                    (appendLowChecks 3112 4 4
                      eightLowFamily1Checked3112
                      eightLowFamily1Checked3116)
                    (appendLowChecks 3120 4 4
                      eightLowFamily1Checked3120
                      eightLowFamily1Checked3124))))))
          (appendLowChecks 3128 120 120
            (appendLowChecks 3128 60 60
              (appendLowChecks 3128 28 32
                (appendLowChecks 3128 12 16
                  (appendLowChecks 3128 4 8
                    eightLowFamily1Checked3128
                    (appendLowChecks 3132 4 4
                      eightLowFamily1Checked3132
                      eightLowFamily1Checked3136))
                  (appendLowChecks 3140 8 8
                    (appendLowChecks 3140 4 4
                      eightLowFamily1Checked3140
                      eightLowFamily1Checked3144)
                    (appendLowChecks 3148 4 4
                      eightLowFamily1Checked3148
                      eightLowFamily1Checked3152)))
                (appendLowChecks 3156 16 16
                  (appendLowChecks 3156 8 8
                    (appendLowChecks 3156 4 4
                      eightLowFamily1Checked3156
                      eightLowFamily1Checked3160)
                    (appendLowChecks 3164 4 4
                      eightLowFamily1Checked3164
                      eightLowFamily1Checked3168))
                  (appendLowChecks 3172 8 8
                    (appendLowChecks 3172 4 4
                      eightLowFamily1Checked3172
                      eightLowFamily1Checked3176)
                    (appendLowChecks 3180 4 4
                      eightLowFamily1Checked3180
                      eightLowFamily1Checked3184))))
              (appendLowChecks 3188 28 32
                (appendLowChecks 3188 12 16
                  (appendLowChecks 3188 4 8
                    eightLowFamily1Checked3188
                    (appendLowChecks 3192 4 4
                      eightLowFamily1Checked3192
                      eightLowFamily1Checked3196))
                  (appendLowChecks 3200 8 8
                    (appendLowChecks 3200 4 4
                      eightLowFamily1Checked3200
                      eightLowFamily1Checked3204)
                    (appendLowChecks 3208 4 4
                      eightLowFamily1Checked3208
                      eightLowFamily1Checked3212)))
                (appendLowChecks 3216 16 16
                  (appendLowChecks 3216 8 8
                    (appendLowChecks 3216 4 4
                      eightLowFamily1Checked3216
                      eightLowFamily1Checked3220)
                    (appendLowChecks 3224 4 4
                      eightLowFamily1Checked3224
                      eightLowFamily1Checked3228))
                  (appendLowChecks 3232 8 8
                    (appendLowChecks 3232 4 4
                      eightLowFamily1Checked3232
                      eightLowFamily1Checked3236)
                    (appendLowChecks 3240 4 4
                      eightLowFamily1Checked3240
                      eightLowFamily1Checked3244)))))
            (appendLowChecks 3248 60 60
              (appendLowChecks 3248 28 32
                (appendLowChecks 3248 12 16
                  (appendLowChecks 3248 4 8
                    eightLowFamily1Checked3248
                    (appendLowChecks 3252 4 4
                      eightLowFamily1Checked3252
                      eightLowFamily1Checked3256))
                  (appendLowChecks 3260 8 8
                    (appendLowChecks 3260 4 4
                      eightLowFamily1Checked3260
                      eightLowFamily1Checked3264)
                    (appendLowChecks 3268 4 4
                      eightLowFamily1Checked3268
                      eightLowFamily1Checked3272)))
                (appendLowChecks 3276 16 16
                  (appendLowChecks 3276 8 8
                    (appendLowChecks 3276 4 4
                      eightLowFamily1Checked3276
                      eightLowFamily1Checked3280)
                    (appendLowChecks 3284 4 4
                      eightLowFamily1Checked3284
                      eightLowFamily1Checked3288))
                  (appendLowChecks 3292 8 8
                    (appendLowChecks 3292 4 4
                      eightLowFamily1Checked3292
                      eightLowFamily1Checked3296)
                    (appendLowChecks 3300 4 4
                      eightLowFamily1Checked3300
                      eightLowFamily1Checked3304))))
              (appendLowChecks 3308 28 32
                (appendLowChecks 3308 12 16
                  (appendLowChecks 3308 4 8
                    eightLowFamily1Checked3308
                    (appendLowChecks 3312 4 4
                      eightLowFamily1Checked3312
                      eightLowFamily1Checked3316))
                  (appendLowChecks 3320 8 8
                    (appendLowChecks 3320 4 4
                      eightLowFamily1Checked3320
                      eightLowFamily1Checked3324)
                    (appendLowChecks 3328 4 4
                      eightLowFamily1Checked3328
                      eightLowFamily1Checked3332)))
                (appendLowChecks 3336 16 16
                  (appendLowChecks 3336 8 8
                    (appendLowChecks 3336 4 4
                      eightLowFamily1Checked3336
                      eightLowFamily1Checked3340)
                    (appendLowChecks 3344 4 4
                      eightLowFamily1Checked3344
                      eightLowFamily1Checked3348))
                  (appendLowChecks 3352 8 8
                    (appendLowChecks 3352 4 4
                      eightLowFamily1Checked3352
                      eightLowFamily1Checked3356)
                    (appendLowChecks 3360 4 4
                      eightLowFamily1Checked3360
                      eightLowFamily1Checked3364)))))))
        (appendLowChecks 3368 240 242
          (appendLowChecks 3368 120 120
            (appendLowChecks 3368 60 60
              (appendLowChecks 3368 28 32
                (appendLowChecks 3368 12 16
                  (appendLowChecks 3368 4 8
                    eightLowFamily1Checked3368
                    (appendLowChecks 3372 4 4
                      eightLowFamily1Checked3372
                      eightLowFamily1Checked3376))
                  (appendLowChecks 3380 8 8
                    (appendLowChecks 3380 4 4
                      eightLowFamily1Checked3380
                      eightLowFamily1Checked3384)
                    (appendLowChecks 3388 4 4
                      eightLowFamily1Checked3388
                      eightLowFamily1Checked3392)))
                (appendLowChecks 3396 16 16
                  (appendLowChecks 3396 8 8
                    (appendLowChecks 3396 4 4
                      eightLowFamily1Checked3396
                      eightLowFamily1Checked3400)
                    (appendLowChecks 3404 4 4
                      eightLowFamily1Checked3404
                      eightLowFamily1Checked3408))
                  (appendLowChecks 3412 8 8
                    (appendLowChecks 3412 4 4
                      eightLowFamily1Checked3412
                      eightLowFamily1Checked3416)
                    (appendLowChecks 3420 4 4
                      eightLowFamily1Checked3420
                      eightLowFamily1Checked3424))))
              (appendLowChecks 3428 28 32
                (appendLowChecks 3428 12 16
                  (appendLowChecks 3428 4 8
                    eightLowFamily1Checked3428
                    (appendLowChecks 3432 4 4
                      eightLowFamily1Checked3432
                      eightLowFamily1Checked3436))
                  (appendLowChecks 3440 8 8
                    (appendLowChecks 3440 4 4
                      eightLowFamily1Checked3440
                      eightLowFamily1Checked3444)
                    (appendLowChecks 3448 4 4
                      eightLowFamily1Checked3448
                      eightLowFamily1Checked3452)))
                (appendLowChecks 3456 16 16
                  (appendLowChecks 3456 8 8
                    (appendLowChecks 3456 4 4
                      eightLowFamily1Checked3456
                      eightLowFamily1Checked3460)
                    (appendLowChecks 3464 4 4
                      eightLowFamily1Checked3464
                      eightLowFamily1Checked3468))
                  (appendLowChecks 3472 8 8
                    (appendLowChecks 3472 4 4
                      eightLowFamily1Checked3472
                      eightLowFamily1Checked3476)
                    (appendLowChecks 3480 4 4
                      eightLowFamily1Checked3480
                      eightLowFamily1Checked3484)))))
            (appendLowChecks 3488 60 60
              (appendLowChecks 3488 28 32
                (appendLowChecks 3488 12 16
                  (appendLowChecks 3488 4 8
                    eightLowFamily1Checked3488
                    (appendLowChecks 3492 4 4
                      eightLowFamily1Checked3492
                      eightLowFamily1Checked3496))
                  (appendLowChecks 3500 8 8
                    (appendLowChecks 3500 4 4
                      eightLowFamily1Checked3500
                      eightLowFamily1Checked3504)
                    (appendLowChecks 3508 4 4
                      eightLowFamily1Checked3508
                      eightLowFamily1Checked3512)))
                (appendLowChecks 3516 16 16
                  (appendLowChecks 3516 8 8
                    (appendLowChecks 3516 4 4
                      eightLowFamily1Checked3516
                      eightLowFamily1Checked3520)
                    (appendLowChecks 3524 4 4
                      eightLowFamily1Checked3524
                      eightLowFamily1Checked3528))
                  (appendLowChecks 3532 8 8
                    (appendLowChecks 3532 4 4
                      eightLowFamily1Checked3532
                      eightLowFamily1Checked3536)
                    (appendLowChecks 3540 4 4
                      eightLowFamily1Checked3540
                      eightLowFamily1Checked3544))))
              (appendLowChecks 3548 28 32
                (appendLowChecks 3548 12 16
                  (appendLowChecks 3548 4 8
                    eightLowFamily1Checked3548
                    (appendLowChecks 3552 4 4
                      eightLowFamily1Checked3552
                      eightLowFamily1Checked3556))
                  (appendLowChecks 3560 8 8
                    (appendLowChecks 3560 4 4
                      eightLowFamily1Checked3560
                      eightLowFamily1Checked3564)
                    (appendLowChecks 3568 4 4
                      eightLowFamily1Checked3568
                      eightLowFamily1Checked3572)))
                (appendLowChecks 3576 16 16
                  (appendLowChecks 3576 8 8
                    (appendLowChecks 3576 4 4
                      eightLowFamily1Checked3576
                      eightLowFamily1Checked3580)
                    (appendLowChecks 3584 4 4
                      eightLowFamily1Checked3584
                      eightLowFamily1Checked3588))
                  (appendLowChecks 3592 8 8
                    (appendLowChecks 3592 4 4
                      eightLowFamily1Checked3592
                      eightLowFamily1Checked3596)
                    (appendLowChecks 3600 4 4
                      eightLowFamily1Checked3600
                      eightLowFamily1Checked3604))))))
          (appendLowChecks 3608 120 122
            (appendLowChecks 3608 60 60
              (appendLowChecks 3608 28 32
                (appendLowChecks 3608 12 16
                  (appendLowChecks 3608 4 8
                    eightLowFamily1Checked3608
                    (appendLowChecks 3612 4 4
                      eightLowFamily1Checked3612
                      eightLowFamily1Checked3616))
                  (appendLowChecks 3620 8 8
                    (appendLowChecks 3620 4 4
                      eightLowFamily1Checked3620
                      eightLowFamily1Checked3624)
                    (appendLowChecks 3628 4 4
                      eightLowFamily1Checked3628
                      eightLowFamily1Checked3632)))
                (appendLowChecks 3636 16 16
                  (appendLowChecks 3636 8 8
                    (appendLowChecks 3636 4 4
                      eightLowFamily1Checked3636
                      eightLowFamily1Checked3640)
                    (appendLowChecks 3644 4 4
                      eightLowFamily1Checked3644
                      eightLowFamily1Checked3648))
                  (appendLowChecks 3652 8 8
                    (appendLowChecks 3652 4 4
                      eightLowFamily1Checked3652
                      eightLowFamily1Checked3656)
                    (appendLowChecks 3660 4 4
                      eightLowFamily1Checked3660
                      eightLowFamily1Checked3664))))
              (appendLowChecks 3668 28 32
                (appendLowChecks 3668 12 16
                  (appendLowChecks 3668 4 8
                    eightLowFamily1Checked3668
                    (appendLowChecks 3672 4 4
                      eightLowFamily1Checked3672
                      eightLowFamily1Checked3676))
                  (appendLowChecks 3680 8 8
                    (appendLowChecks 3680 4 4
                      eightLowFamily1Checked3680
                      eightLowFamily1Checked3684)
                    (appendLowChecks 3688 4 4
                      eightLowFamily1Checked3688
                      eightLowFamily1Checked3692)))
                (appendLowChecks 3696 16 16
                  (appendLowChecks 3696 8 8
                    (appendLowChecks 3696 4 4
                      eightLowFamily1Checked3696
                      eightLowFamily1Checked3700)
                    (appendLowChecks 3704 4 4
                      eightLowFamily1Checked3704
                      eightLowFamily1Checked3708))
                  (appendLowChecks 3712 8 8
                    (appendLowChecks 3712 4 4
                      eightLowFamily1Checked3712
                      eightLowFamily1Checked3716)
                    (appendLowChecks 3720 4 4
                      eightLowFamily1Checked3720
                      eightLowFamily1Checked3724)))))
            (appendLowChecks 3728 60 62
              (appendLowChecks 3728 28 32
                (appendLowChecks 3728 12 16
                  (appendLowChecks 3728 4 8
                    eightLowFamily1Checked3728
                    (appendLowChecks 3732 4 4
                      eightLowFamily1Checked3732
                      eightLowFamily1Checked3736))
                  (appendLowChecks 3740 8 8
                    (appendLowChecks 3740 4 4
                      eightLowFamily1Checked3740
                      eightLowFamily1Checked3744)
                    (appendLowChecks 3748 4 4
                      eightLowFamily1Checked3748
                      eightLowFamily1Checked3752)))
                (appendLowChecks 3756 16 16
                  (appendLowChecks 3756 8 8
                    (appendLowChecks 3756 4 4
                      eightLowFamily1Checked3756
                      eightLowFamily1Checked3760)
                    (appendLowChecks 3764 4 4
                      eightLowFamily1Checked3764
                      eightLowFamily1Checked3768))
                  (appendLowChecks 3772 8 8
                    (appendLowChecks 3772 4 4
                      eightLowFamily1Checked3772
                      eightLowFamily1Checked3776)
                    (appendLowChecks 3780 4 4
                      eightLowFamily1Checked3780
                      eightLowFamily1Checked3784))))
              (appendLowChecks 3788 32 30
                (appendLowChecks 3788 16 16
                  (appendLowChecks 3788 8 8
                    (appendLowChecks 3788 4 4
                      eightLowFamily1Checked3788
                      eightLowFamily1Checked3792)
                    (appendLowChecks 3796 4 4
                      eightLowFamily1Checked3796
                      eightLowFamily1Checked3800))
                  (appendLowChecks 3804 8 8
                    (appendLowChecks 3804 4 4
                      eightLowFamily1Checked3804
                      eightLowFamily1Checked3808)
                    (appendLowChecks 3812 4 4
                      eightLowFamily1Checked3812
                      eightLowFamily1Checked3816)))
                (appendLowChecks 3820 16 14
                  (appendLowChecks 3820 8 8
                    (appendLowChecks 3820 4 4
                      eightLowFamily1Checked3820
                      eightLowFamily1Checked3824)
                    (appendLowChecks 3828 4 4
                      eightLowFamily1Checked3828
                      eightLowFamily1Checked3832))
                  (appendLowChecks 3836 8 6
                    (appendLowChecks 3836 4 4
                      eightLowFamily1Checked3836
                      eightLowFamily1Checked3840)
                    (appendLowChecks 3844 4 2
                      eightLowFamily1Checked3844
                      eightLowFamily1Checked3848))))))))))

set_option maxHeartbeats 0 in
theorem depthEightLowFamily1 (n : ℕ) (member : eightLowTarget1.getLsbD n = true) :
    ¬ diameterAtMost n 8 := by
  obtain ⟨lo, hi⟩ := eightLowTarget1_bounds n member
  exact depthEightLowFamily1OfChecks allLowChecks n lo hi member

end OMA.S_oeis_a383586
