import DepthEightLowFamily2Assembly
import DepthEightLowFamily2Batch0
import DepthEightLowFamily2Batch1
import DepthEightLowFamily2Batch2
import DepthEightLowFamily2Batch3
import DepthEightLowFamily2Batch4
import DepthEightLowFamily2Batch5
import DepthEightLowFamily2Batch6
import DepthEightLowFamily2Batch7
import DepthEightLowFamily2Batch8
import DepthEightLowFamily2Batch9
import DepthEightLowFamily2Batch10
import DepthEightLowFamily2Batch11
import DepthEightLowFamily2Batch12
import DepthEightLowFamily2Batch13
import DepthEightLowFamily2Batch14
import DepthEightLowFamily2Batch15
import DepthEightLowFamily2Batch16
import DepthEightLowFamily2Batch17
import DepthEightLowFamily2Batch18
import DepthEightLowFamily2Batch19
import DepthEightLowFamily2Batch20
import DepthEightLowFamily2Batch21
import DepthEightLowFamily2Batch22
import DepthEightLowFamily2Batch23
import DepthEightLowFamily2Batch24
import DepthEightLowFamily2Batch25
import DepthEightLowFamily2Batch26
import DepthEightLowFamily2Batch27
import DepthEightLowFamily2Batch28
import DepthEightLowFamily2Batch29
import DepthEightLowFamily2Batch30
import DepthEightLowFamily2Batch31
import DepthEightLowFamily2Batch32
import DepthEightLowFamily2Batch33
import DepthEightLowFamily2Batch34
import DepthEightLowFamily2Batch35
import DepthEightLowFamily2Batch36
import DepthEightLowFamily2Batch37
import DepthEightLowFamily2Batch38
import DepthEightLowFamily2Batch39
import DepthEightLowFamily2Batch40
import DepthEightLowFamily2Batch41
import DepthEightLowFamily2Batch42
import DepthEightLowFamily2Batch43
import DepthEightLowFamily2Batch44
import DepthEightLowFamily2Batch45
import DepthEightLowFamily2Batch46
import DepthEightLowFamily2Batch47
import DepthEightLowFamily2Batch48
import DepthEightLowFamily2Batch49
import DepthEightLowFamily2Batch50
import DepthEightLowFamily2Batch51
import DepthEightLowFamily2Batch52
import DepthEightLowFamily2Batch53
import DepthEightLowFamily2Batch54
import DepthEightLowFamily2Batch55
import DepthEightLowFamily2Batch56
import DepthEightLowFamily2Batch57
import DepthEightLowFamily2Batch58
import DepthEightLowFamily2Batch59
import DepthEightLowFamily2Batch60
import DepthEightLowFamily2Batch61
import DepthEightLowFamily2Batch62
import DepthEightLowFamily2Batch63
import DepthEightLowFamily2Batch64
import DepthEightLowFamily2Batch65
import DepthEightLowFamily2Batch66
import DepthEightLowFamily2Batch67
import DepthEightLowFamily2Batch68
import DepthEightLowFamily2Batch69
import DepthEightLowFamily2Batch70
import DepthEightLowFamily2Batch71
import DepthEightLowFamily2Batch72
import DepthEightLowFamily2Batch73
import DepthEightLowFamily2Batch74
import DepthEightLowFamily2Batch75
import DepthEightLowFamily2Batch76
import DepthEightLowFamily2Batch77
import DepthEightLowFamily2Batch78
import DepthEightLowFamily2Batch79
import DepthEightLowFamily2Batch80
import DepthEightLowFamily2Batch81
import DepthEightLowFamily2Batch82
import DepthEightLowFamily2Batch83
import DepthEightLowFamily2Batch84
import DepthEightLowFamily2Batch85
import DepthEightLowFamily2Batch86
import DepthEightLowFamily2Batch87
import DepthEightLowFamily2Batch88
import DepthEightLowFamily2Batch89
import DepthEightLowFamily2Batch90
import DepthEightLowFamily2Batch91
import DepthEightLowFamily2Batch92
import DepthEightLowFamily2Batch93
import DepthEightLowFamily2Batch94
import DepthEightLowFamily2Batch95
import DepthEightLowFamily2Batch96
import DepthEightLowFamily2Batch97
import DepthEightLowFamily2Batch98
import DepthEightLowFamily2Batch99
import DepthEightLowFamily2Batch100
import DepthEightLowFamily2Batch101
import DepthEightLowFamily2Batch102
import DepthEightLowFamily2Batch103
import DepthEightLowFamily2Batch104
import DepthEightLowFamily2Batch105
import DepthEightLowFamily2Batch106
import DepthEightLowFamily2Batch107
import DepthEightLowFamily2Batch108
import DepthEightLowFamily2Batch109
import DepthEightLowFamily2Batch110
import DepthEightLowFamily2Batch111
import DepthEightLowFamily2Batch112

namespace OMA.S_oeis_a383586

private theorem appendLowChecks (start left right : ℕ)
    (first : (List.range' start left).all eightLowNodeChecked2 = true)
    (second : (List.range' (start + left) right).all eightLowNodeChecked2 = true) :
    (List.range' start (left + right)).all eightLowNodeChecked2 = true := by
  simp only [← List.range'_append_1, List.all_append, first, second, Bool.and_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allLowChecks : (List.range' 0 3611).all eightLowNodeChecked2 = true :=
  (appendLowChecks 0 1804 1807
    (appendLowChecks 0 900 904
      (appendLowChecks 0 448 452
        (appendLowChecks 0 224 224
          (appendLowChecks 0 112 112
            (appendLowChecks 0 56 56
              (appendLowChecks 0 28 28
                (appendLowChecks 0 12 16
                  (appendLowChecks 0 4 8
                    eightLowFamily2Checked0
                    (appendLowChecks 4 4 4
                      eightLowFamily2Checked4
                      eightLowFamily2Checked8))
                  (appendLowChecks 12 8 8
                    (appendLowChecks 12 4 4
                      eightLowFamily2Checked12
                      eightLowFamily2Checked16)
                    (appendLowChecks 20 4 4
                      eightLowFamily2Checked20
                      eightLowFamily2Checked24)))
                (appendLowChecks 28 12 16
                  (appendLowChecks 28 4 8
                    eightLowFamily2Checked28
                    (appendLowChecks 32 4 4
                      eightLowFamily2Checked32
                      eightLowFamily2Checked36))
                  (appendLowChecks 40 8 8
                    (appendLowChecks 40 4 4
                      eightLowFamily2Checked40
                      eightLowFamily2Checked44)
                    (appendLowChecks 48 4 4
                      eightLowFamily2Checked48
                      eightLowFamily2Checked52))))
              (appendLowChecks 56 28 28
                (appendLowChecks 56 12 16
                  (appendLowChecks 56 4 8
                    eightLowFamily2Checked56
                    (appendLowChecks 60 4 4
                      eightLowFamily2Checked60
                      eightLowFamily2Checked64))
                  (appendLowChecks 68 8 8
                    (appendLowChecks 68 4 4
                      eightLowFamily2Checked68
                      eightLowFamily2Checked72)
                    (appendLowChecks 76 4 4
                      eightLowFamily2Checked76
                      eightLowFamily2Checked80)))
                (appendLowChecks 84 12 16
                  (appendLowChecks 84 4 8
                    eightLowFamily2Checked84
                    (appendLowChecks 88 4 4
                      eightLowFamily2Checked88
                      eightLowFamily2Checked92))
                  (appendLowChecks 96 8 8
                    (appendLowChecks 96 4 4
                      eightLowFamily2Checked96
                      eightLowFamily2Checked100)
                    (appendLowChecks 104 4 4
                      eightLowFamily2Checked104
                      eightLowFamily2Checked108)))))
            (appendLowChecks 112 56 56
              (appendLowChecks 112 28 28
                (appendLowChecks 112 12 16
                  (appendLowChecks 112 4 8
                    eightLowFamily2Checked112
                    (appendLowChecks 116 4 4
                      eightLowFamily2Checked116
                      eightLowFamily2Checked120))
                  (appendLowChecks 124 8 8
                    (appendLowChecks 124 4 4
                      eightLowFamily2Checked124
                      eightLowFamily2Checked128)
                    (appendLowChecks 132 4 4
                      eightLowFamily2Checked132
                      eightLowFamily2Checked136)))
                (appendLowChecks 140 12 16
                  (appendLowChecks 140 4 8
                    eightLowFamily2Checked140
                    (appendLowChecks 144 4 4
                      eightLowFamily2Checked144
                      eightLowFamily2Checked148))
                  (appendLowChecks 152 8 8
                    (appendLowChecks 152 4 4
                      eightLowFamily2Checked152
                      eightLowFamily2Checked156)
                    (appendLowChecks 160 4 4
                      eightLowFamily2Checked160
                      eightLowFamily2Checked164))))
              (appendLowChecks 168 28 28
                (appendLowChecks 168 12 16
                  (appendLowChecks 168 4 8
                    eightLowFamily2Checked168
                    (appendLowChecks 172 4 4
                      eightLowFamily2Checked172
                      eightLowFamily2Checked176))
                  (appendLowChecks 180 8 8
                    (appendLowChecks 180 4 4
                      eightLowFamily2Checked180
                      eightLowFamily2Checked184)
                    (appendLowChecks 188 4 4
                      eightLowFamily2Checked188
                      eightLowFamily2Checked192)))
                (appendLowChecks 196 12 16
                  (appendLowChecks 196 4 8
                    eightLowFamily2Checked196
                    (appendLowChecks 200 4 4
                      eightLowFamily2Checked200
                      eightLowFamily2Checked204))
                  (appendLowChecks 208 8 8
                    (appendLowChecks 208 4 4
                      eightLowFamily2Checked208
                      eightLowFamily2Checked212)
                    (appendLowChecks 216 4 4
                      eightLowFamily2Checked216
                      eightLowFamily2Checked220))))))
          (appendLowChecks 224 112 112
            (appendLowChecks 224 56 56
              (appendLowChecks 224 28 28
                (appendLowChecks 224 12 16
                  (appendLowChecks 224 4 8
                    eightLowFamily2Checked224
                    (appendLowChecks 228 4 4
                      eightLowFamily2Checked228
                      eightLowFamily2Checked232))
                  (appendLowChecks 236 8 8
                    (appendLowChecks 236 4 4
                      eightLowFamily2Checked236
                      eightLowFamily2Checked240)
                    (appendLowChecks 244 4 4
                      eightLowFamily2Checked244
                      eightLowFamily2Checked248)))
                (appendLowChecks 252 12 16
                  (appendLowChecks 252 4 8
                    eightLowFamily2Checked252
                    (appendLowChecks 256 4 4
                      eightLowFamily2Checked256
                      eightLowFamily2Checked260))
                  (appendLowChecks 264 8 8
                    (appendLowChecks 264 4 4
                      eightLowFamily2Checked264
                      eightLowFamily2Checked268)
                    (appendLowChecks 272 4 4
                      eightLowFamily2Checked272
                      eightLowFamily2Checked276))))
              (appendLowChecks 280 28 28
                (appendLowChecks 280 12 16
                  (appendLowChecks 280 4 8
                    eightLowFamily2Checked280
                    (appendLowChecks 284 4 4
                      eightLowFamily2Checked284
                      eightLowFamily2Checked288))
                  (appendLowChecks 292 8 8
                    (appendLowChecks 292 4 4
                      eightLowFamily2Checked292
                      eightLowFamily2Checked296)
                    (appendLowChecks 300 4 4
                      eightLowFamily2Checked300
                      eightLowFamily2Checked304)))
                (appendLowChecks 308 12 16
                  (appendLowChecks 308 4 8
                    eightLowFamily2Checked308
                    (appendLowChecks 312 4 4
                      eightLowFamily2Checked312
                      eightLowFamily2Checked316))
                  (appendLowChecks 320 8 8
                    (appendLowChecks 320 4 4
                      eightLowFamily2Checked320
                      eightLowFamily2Checked324)
                    (appendLowChecks 328 4 4
                      eightLowFamily2Checked328
                      eightLowFamily2Checked332)))))
            (appendLowChecks 336 56 56
              (appendLowChecks 336 28 28
                (appendLowChecks 336 12 16
                  (appendLowChecks 336 4 8
                    eightLowFamily2Checked336
                    (appendLowChecks 340 4 4
                      eightLowFamily2Checked340
                      eightLowFamily2Checked344))
                  (appendLowChecks 348 8 8
                    (appendLowChecks 348 4 4
                      eightLowFamily2Checked348
                      eightLowFamily2Checked352)
                    (appendLowChecks 356 4 4
                      eightLowFamily2Checked356
                      eightLowFamily2Checked360)))
                (appendLowChecks 364 12 16
                  (appendLowChecks 364 4 8
                    eightLowFamily2Checked364
                    (appendLowChecks 368 4 4
                      eightLowFamily2Checked368
                      eightLowFamily2Checked372))
                  (appendLowChecks 376 8 8
                    (appendLowChecks 376 4 4
                      eightLowFamily2Checked376
                      eightLowFamily2Checked380)
                    (appendLowChecks 384 4 4
                      eightLowFamily2Checked384
                      eightLowFamily2Checked388))))
              (appendLowChecks 392 28 28
                (appendLowChecks 392 12 16
                  (appendLowChecks 392 4 8
                    eightLowFamily2Checked392
                    (appendLowChecks 396 4 4
                      eightLowFamily2Checked396
                      eightLowFamily2Checked400))
                  (appendLowChecks 404 8 8
                    (appendLowChecks 404 4 4
                      eightLowFamily2Checked404
                      eightLowFamily2Checked408)
                    (appendLowChecks 412 4 4
                      eightLowFamily2Checked412
                      eightLowFamily2Checked416)))
                (appendLowChecks 420 12 16
                  (appendLowChecks 420 4 8
                    eightLowFamily2Checked420
                    (appendLowChecks 424 4 4
                      eightLowFamily2Checked424
                      eightLowFamily2Checked428))
                  (appendLowChecks 432 8 8
                    (appendLowChecks 432 4 4
                      eightLowFamily2Checked432
                      eightLowFamily2Checked436)
                    (appendLowChecks 440 4 4
                      eightLowFamily2Checked440
                      eightLowFamily2Checked444)))))))
        (appendLowChecks 448 224 228
          (appendLowChecks 448 112 112
            (appendLowChecks 448 56 56
              (appendLowChecks 448 28 28
                (appendLowChecks 448 12 16
                  (appendLowChecks 448 4 8
                    eightLowFamily2Checked448
                    (appendLowChecks 452 4 4
                      eightLowFamily2Checked452
                      eightLowFamily2Checked456))
                  (appendLowChecks 460 8 8
                    (appendLowChecks 460 4 4
                      eightLowFamily2Checked460
                      eightLowFamily2Checked464)
                    (appendLowChecks 468 4 4
                      eightLowFamily2Checked468
                      eightLowFamily2Checked472)))
                (appendLowChecks 476 12 16
                  (appendLowChecks 476 4 8
                    eightLowFamily2Checked476
                    (appendLowChecks 480 4 4
                      eightLowFamily2Checked480
                      eightLowFamily2Checked484))
                  (appendLowChecks 488 8 8
                    (appendLowChecks 488 4 4
                      eightLowFamily2Checked488
                      eightLowFamily2Checked492)
                    (appendLowChecks 496 4 4
                      eightLowFamily2Checked496
                      eightLowFamily2Checked500))))
              (appendLowChecks 504 28 28
                (appendLowChecks 504 12 16
                  (appendLowChecks 504 4 8
                    eightLowFamily2Checked504
                    (appendLowChecks 508 4 4
                      eightLowFamily2Checked508
                      eightLowFamily2Checked512))
                  (appendLowChecks 516 8 8
                    (appendLowChecks 516 4 4
                      eightLowFamily2Checked516
                      eightLowFamily2Checked520)
                    (appendLowChecks 524 4 4
                      eightLowFamily2Checked524
                      eightLowFamily2Checked528)))
                (appendLowChecks 532 12 16
                  (appendLowChecks 532 4 8
                    eightLowFamily2Checked532
                    (appendLowChecks 536 4 4
                      eightLowFamily2Checked536
                      eightLowFamily2Checked540))
                  (appendLowChecks 544 8 8
                    (appendLowChecks 544 4 4
                      eightLowFamily2Checked544
                      eightLowFamily2Checked548)
                    (appendLowChecks 552 4 4
                      eightLowFamily2Checked552
                      eightLowFamily2Checked556)))))
            (appendLowChecks 560 56 56
              (appendLowChecks 560 28 28
                (appendLowChecks 560 12 16
                  (appendLowChecks 560 4 8
                    eightLowFamily2Checked560
                    (appendLowChecks 564 4 4
                      eightLowFamily2Checked564
                      eightLowFamily2Checked568))
                  (appendLowChecks 572 8 8
                    (appendLowChecks 572 4 4
                      eightLowFamily2Checked572
                      eightLowFamily2Checked576)
                    (appendLowChecks 580 4 4
                      eightLowFamily2Checked580
                      eightLowFamily2Checked584)))
                (appendLowChecks 588 12 16
                  (appendLowChecks 588 4 8
                    eightLowFamily2Checked588
                    (appendLowChecks 592 4 4
                      eightLowFamily2Checked592
                      eightLowFamily2Checked596))
                  (appendLowChecks 600 8 8
                    (appendLowChecks 600 4 4
                      eightLowFamily2Checked600
                      eightLowFamily2Checked604)
                    (appendLowChecks 608 4 4
                      eightLowFamily2Checked608
                      eightLowFamily2Checked612))))
              (appendLowChecks 616 28 28
                (appendLowChecks 616 12 16
                  (appendLowChecks 616 4 8
                    eightLowFamily2Checked616
                    (appendLowChecks 620 4 4
                      eightLowFamily2Checked620
                      eightLowFamily2Checked624))
                  (appendLowChecks 628 8 8
                    (appendLowChecks 628 4 4
                      eightLowFamily2Checked628
                      eightLowFamily2Checked632)
                    (appendLowChecks 636 4 4
                      eightLowFamily2Checked636
                      eightLowFamily2Checked640)))
                (appendLowChecks 644 12 16
                  (appendLowChecks 644 4 8
                    eightLowFamily2Checked644
                    (appendLowChecks 648 4 4
                      eightLowFamily2Checked648
                      eightLowFamily2Checked652))
                  (appendLowChecks 656 8 8
                    (appendLowChecks 656 4 4
                      eightLowFamily2Checked656
                      eightLowFamily2Checked660)
                    (appendLowChecks 664 4 4
                      eightLowFamily2Checked664
                      eightLowFamily2Checked668))))))
          (appendLowChecks 672 112 116
            (appendLowChecks 672 56 56
              (appendLowChecks 672 28 28
                (appendLowChecks 672 12 16
                  (appendLowChecks 672 4 8
                    eightLowFamily2Checked672
                    (appendLowChecks 676 4 4
                      eightLowFamily2Checked676
                      eightLowFamily2Checked680))
                  (appendLowChecks 684 8 8
                    (appendLowChecks 684 4 4
                      eightLowFamily2Checked684
                      eightLowFamily2Checked688)
                    (appendLowChecks 692 4 4
                      eightLowFamily2Checked692
                      eightLowFamily2Checked696)))
                (appendLowChecks 700 12 16
                  (appendLowChecks 700 4 8
                    eightLowFamily2Checked700
                    (appendLowChecks 704 4 4
                      eightLowFamily2Checked704
                      eightLowFamily2Checked708))
                  (appendLowChecks 712 8 8
                    (appendLowChecks 712 4 4
                      eightLowFamily2Checked712
                      eightLowFamily2Checked716)
                    (appendLowChecks 720 4 4
                      eightLowFamily2Checked720
                      eightLowFamily2Checked724))))
              (appendLowChecks 728 28 28
                (appendLowChecks 728 12 16
                  (appendLowChecks 728 4 8
                    eightLowFamily2Checked728
                    (appendLowChecks 732 4 4
                      eightLowFamily2Checked732
                      eightLowFamily2Checked736))
                  (appendLowChecks 740 8 8
                    (appendLowChecks 740 4 4
                      eightLowFamily2Checked740
                      eightLowFamily2Checked744)
                    (appendLowChecks 748 4 4
                      eightLowFamily2Checked748
                      eightLowFamily2Checked752)))
                (appendLowChecks 756 12 16
                  (appendLowChecks 756 4 8
                    eightLowFamily2Checked756
                    (appendLowChecks 760 4 4
                      eightLowFamily2Checked760
                      eightLowFamily2Checked764))
                  (appendLowChecks 768 8 8
                    (appendLowChecks 768 4 4
                      eightLowFamily2Checked768
                      eightLowFamily2Checked772)
                    (appendLowChecks 776 4 4
                      eightLowFamily2Checked776
                      eightLowFamily2Checked780)))))
            (appendLowChecks 784 56 60
              (appendLowChecks 784 28 28
                (appendLowChecks 784 12 16
                  (appendLowChecks 784 4 8
                    eightLowFamily2Checked784
                    (appendLowChecks 788 4 4
                      eightLowFamily2Checked788
                      eightLowFamily2Checked792))
                  (appendLowChecks 796 8 8
                    (appendLowChecks 796 4 4
                      eightLowFamily2Checked796
                      eightLowFamily2Checked800)
                    (appendLowChecks 804 4 4
                      eightLowFamily2Checked804
                      eightLowFamily2Checked808)))
                (appendLowChecks 812 12 16
                  (appendLowChecks 812 4 8
                    eightLowFamily2Checked812
                    (appendLowChecks 816 4 4
                      eightLowFamily2Checked816
                      eightLowFamily2Checked820))
                  (appendLowChecks 824 8 8
                    (appendLowChecks 824 4 4
                      eightLowFamily2Checked824
                      eightLowFamily2Checked828)
                    (appendLowChecks 832 4 4
                      eightLowFamily2Checked832
                      eightLowFamily2Checked836))))
              (appendLowChecks 840 28 32
                (appendLowChecks 840 12 16
                  (appendLowChecks 840 4 8
                    eightLowFamily2Checked840
                    (appendLowChecks 844 4 4
                      eightLowFamily2Checked844
                      eightLowFamily2Checked848))
                  (appendLowChecks 852 8 8
                    (appendLowChecks 852 4 4
                      eightLowFamily2Checked852
                      eightLowFamily2Checked856)
                    (appendLowChecks 860 4 4
                      eightLowFamily2Checked860
                      eightLowFamily2Checked864)))
                (appendLowChecks 868 16 16
                  (appendLowChecks 868 8 8
                    (appendLowChecks 868 4 4
                      eightLowFamily2Checked868
                      eightLowFamily2Checked872)
                    (appendLowChecks 876 4 4
                      eightLowFamily2Checked876
                      eightLowFamily2Checked880))
                  (appendLowChecks 884 8 8
                    (appendLowChecks 884 4 4
                      eightLowFamily2Checked884
                      eightLowFamily2Checked888)
                    (appendLowChecks 892 4 4
                      eightLowFamily2Checked892
                      eightLowFamily2Checked896))))))))
      (appendLowChecks 900 452 452
        (appendLowChecks 900 224 228
          (appendLowChecks 900 112 112
            (appendLowChecks 900 56 56
              (appendLowChecks 900 28 28
                (appendLowChecks 900 12 16
                  (appendLowChecks 900 4 8
                    eightLowFamily2Checked900
                    (appendLowChecks 904 4 4
                      eightLowFamily2Checked904
                      eightLowFamily2Checked908))
                  (appendLowChecks 912 8 8
                    (appendLowChecks 912 4 4
                      eightLowFamily2Checked912
                      eightLowFamily2Checked916)
                    (appendLowChecks 920 4 4
                      eightLowFamily2Checked920
                      eightLowFamily2Checked924)))
                (appendLowChecks 928 12 16
                  (appendLowChecks 928 4 8
                    eightLowFamily2Checked928
                    (appendLowChecks 932 4 4
                      eightLowFamily2Checked932
                      eightLowFamily2Checked936))
                  (appendLowChecks 940 8 8
                    (appendLowChecks 940 4 4
                      eightLowFamily2Checked940
                      eightLowFamily2Checked944)
                    (appendLowChecks 948 4 4
                      eightLowFamily2Checked948
                      eightLowFamily2Checked952))))
              (appendLowChecks 956 28 28
                (appendLowChecks 956 12 16
                  (appendLowChecks 956 4 8
                    eightLowFamily2Checked956
                    (appendLowChecks 960 4 4
                      eightLowFamily2Checked960
                      eightLowFamily2Checked964))
                  (appendLowChecks 968 8 8
                    (appendLowChecks 968 4 4
                      eightLowFamily2Checked968
                      eightLowFamily2Checked972)
                    (appendLowChecks 976 4 4
                      eightLowFamily2Checked976
                      eightLowFamily2Checked980)))
                (appendLowChecks 984 12 16
                  (appendLowChecks 984 4 8
                    eightLowFamily2Checked984
                    (appendLowChecks 988 4 4
                      eightLowFamily2Checked988
                      eightLowFamily2Checked992))
                  (appendLowChecks 996 8 8
                    (appendLowChecks 996 4 4
                      eightLowFamily2Checked996
                      eightLowFamily2Checked1000)
                    (appendLowChecks 1004 4 4
                      eightLowFamily2Checked1004
                      eightLowFamily2Checked1008)))))
            (appendLowChecks 1012 56 56
              (appendLowChecks 1012 28 28
                (appendLowChecks 1012 12 16
                  (appendLowChecks 1012 4 8
                    eightLowFamily2Checked1012
                    (appendLowChecks 1016 4 4
                      eightLowFamily2Checked1016
                      eightLowFamily2Checked1020))
                  (appendLowChecks 1024 8 8
                    (appendLowChecks 1024 4 4
                      eightLowFamily2Checked1024
                      eightLowFamily2Checked1028)
                    (appendLowChecks 1032 4 4
                      eightLowFamily2Checked1032
                      eightLowFamily2Checked1036)))
                (appendLowChecks 1040 12 16
                  (appendLowChecks 1040 4 8
                    eightLowFamily2Checked1040
                    (appendLowChecks 1044 4 4
                      eightLowFamily2Checked1044
                      eightLowFamily2Checked1048))
                  (appendLowChecks 1052 8 8
                    (appendLowChecks 1052 4 4
                      eightLowFamily2Checked1052
                      eightLowFamily2Checked1056)
                    (appendLowChecks 1060 4 4
                      eightLowFamily2Checked1060
                      eightLowFamily2Checked1064))))
              (appendLowChecks 1068 28 28
                (appendLowChecks 1068 12 16
                  (appendLowChecks 1068 4 8
                    eightLowFamily2Checked1068
                    (appendLowChecks 1072 4 4
                      eightLowFamily2Checked1072
                      eightLowFamily2Checked1076))
                  (appendLowChecks 1080 8 8
                    (appendLowChecks 1080 4 4
                      eightLowFamily2Checked1080
                      eightLowFamily2Checked1084)
                    (appendLowChecks 1088 4 4
                      eightLowFamily2Checked1088
                      eightLowFamily2Checked1092)))
                (appendLowChecks 1096 12 16
                  (appendLowChecks 1096 4 8
                    eightLowFamily2Checked1096
                    (appendLowChecks 1100 4 4
                      eightLowFamily2Checked1100
                      eightLowFamily2Checked1104))
                  (appendLowChecks 1108 8 8
                    (appendLowChecks 1108 4 4
                      eightLowFamily2Checked1108
                      eightLowFamily2Checked1112)
                    (appendLowChecks 1116 4 4
                      eightLowFamily2Checked1116
                      eightLowFamily2Checked1120))))))
          (appendLowChecks 1124 112 116
            (appendLowChecks 1124 56 56
              (appendLowChecks 1124 28 28
                (appendLowChecks 1124 12 16
                  (appendLowChecks 1124 4 8
                    eightLowFamily2Checked1124
                    (appendLowChecks 1128 4 4
                      eightLowFamily2Checked1128
                      eightLowFamily2Checked1132))
                  (appendLowChecks 1136 8 8
                    (appendLowChecks 1136 4 4
                      eightLowFamily2Checked1136
                      eightLowFamily2Checked1140)
                    (appendLowChecks 1144 4 4
                      eightLowFamily2Checked1144
                      eightLowFamily2Checked1148)))
                (appendLowChecks 1152 12 16
                  (appendLowChecks 1152 4 8
                    eightLowFamily2Checked1152
                    (appendLowChecks 1156 4 4
                      eightLowFamily2Checked1156
                      eightLowFamily2Checked1160))
                  (appendLowChecks 1164 8 8
                    (appendLowChecks 1164 4 4
                      eightLowFamily2Checked1164
                      eightLowFamily2Checked1168)
                    (appendLowChecks 1172 4 4
                      eightLowFamily2Checked1172
                      eightLowFamily2Checked1176))))
              (appendLowChecks 1180 28 28
                (appendLowChecks 1180 12 16
                  (appendLowChecks 1180 4 8
                    eightLowFamily2Checked1180
                    (appendLowChecks 1184 4 4
                      eightLowFamily2Checked1184
                      eightLowFamily2Checked1188))
                  (appendLowChecks 1192 8 8
                    (appendLowChecks 1192 4 4
                      eightLowFamily2Checked1192
                      eightLowFamily2Checked1196)
                    (appendLowChecks 1200 4 4
                      eightLowFamily2Checked1200
                      eightLowFamily2Checked1204)))
                (appendLowChecks 1208 12 16
                  (appendLowChecks 1208 4 8
                    eightLowFamily2Checked1208
                    (appendLowChecks 1212 4 4
                      eightLowFamily2Checked1212
                      eightLowFamily2Checked1216))
                  (appendLowChecks 1220 8 8
                    (appendLowChecks 1220 4 4
                      eightLowFamily2Checked1220
                      eightLowFamily2Checked1224)
                    (appendLowChecks 1228 4 4
                      eightLowFamily2Checked1228
                      eightLowFamily2Checked1232)))))
            (appendLowChecks 1236 56 60
              (appendLowChecks 1236 28 28
                (appendLowChecks 1236 12 16
                  (appendLowChecks 1236 4 8
                    eightLowFamily2Checked1236
                    (appendLowChecks 1240 4 4
                      eightLowFamily2Checked1240
                      eightLowFamily2Checked1244))
                  (appendLowChecks 1248 8 8
                    (appendLowChecks 1248 4 4
                      eightLowFamily2Checked1248
                      eightLowFamily2Checked1252)
                    (appendLowChecks 1256 4 4
                      eightLowFamily2Checked1256
                      eightLowFamily2Checked1260)))
                (appendLowChecks 1264 12 16
                  (appendLowChecks 1264 4 8
                    eightLowFamily2Checked1264
                    (appendLowChecks 1268 4 4
                      eightLowFamily2Checked1268
                      eightLowFamily2Checked1272))
                  (appendLowChecks 1276 8 8
                    (appendLowChecks 1276 4 4
                      eightLowFamily2Checked1276
                      eightLowFamily2Checked1280)
                    (appendLowChecks 1284 4 4
                      eightLowFamily2Checked1284
                      eightLowFamily2Checked1288))))
              (appendLowChecks 1292 28 32
                (appendLowChecks 1292 12 16
                  (appendLowChecks 1292 4 8
                    eightLowFamily2Checked1292
                    (appendLowChecks 1296 4 4
                      eightLowFamily2Checked1296
                      eightLowFamily2Checked1300))
                  (appendLowChecks 1304 8 8
                    (appendLowChecks 1304 4 4
                      eightLowFamily2Checked1304
                      eightLowFamily2Checked1308)
                    (appendLowChecks 1312 4 4
                      eightLowFamily2Checked1312
                      eightLowFamily2Checked1316)))
                (appendLowChecks 1320 16 16
                  (appendLowChecks 1320 8 8
                    (appendLowChecks 1320 4 4
                      eightLowFamily2Checked1320
                      eightLowFamily2Checked1324)
                    (appendLowChecks 1328 4 4
                      eightLowFamily2Checked1328
                      eightLowFamily2Checked1332))
                  (appendLowChecks 1336 8 8
                    (appendLowChecks 1336 4 4
                      eightLowFamily2Checked1336
                      eightLowFamily2Checked1340)
                    (appendLowChecks 1344 4 4
                      eightLowFamily2Checked1344
                      eightLowFamily2Checked1348)))))))
        (appendLowChecks 1352 224 228
          (appendLowChecks 1352 112 112
            (appendLowChecks 1352 56 56
              (appendLowChecks 1352 28 28
                (appendLowChecks 1352 12 16
                  (appendLowChecks 1352 4 8
                    eightLowFamily2Checked1352
                    (appendLowChecks 1356 4 4
                      eightLowFamily2Checked1356
                      eightLowFamily2Checked1360))
                  (appendLowChecks 1364 8 8
                    (appendLowChecks 1364 4 4
                      eightLowFamily2Checked1364
                      eightLowFamily2Checked1368)
                    (appendLowChecks 1372 4 4
                      eightLowFamily2Checked1372
                      eightLowFamily2Checked1376)))
                (appendLowChecks 1380 12 16
                  (appendLowChecks 1380 4 8
                    eightLowFamily2Checked1380
                    (appendLowChecks 1384 4 4
                      eightLowFamily2Checked1384
                      eightLowFamily2Checked1388))
                  (appendLowChecks 1392 8 8
                    (appendLowChecks 1392 4 4
                      eightLowFamily2Checked1392
                      eightLowFamily2Checked1396)
                    (appendLowChecks 1400 4 4
                      eightLowFamily2Checked1400
                      eightLowFamily2Checked1404))))
              (appendLowChecks 1408 28 28
                (appendLowChecks 1408 12 16
                  (appendLowChecks 1408 4 8
                    eightLowFamily2Checked1408
                    (appendLowChecks 1412 4 4
                      eightLowFamily2Checked1412
                      eightLowFamily2Checked1416))
                  (appendLowChecks 1420 8 8
                    (appendLowChecks 1420 4 4
                      eightLowFamily2Checked1420
                      eightLowFamily2Checked1424)
                    (appendLowChecks 1428 4 4
                      eightLowFamily2Checked1428
                      eightLowFamily2Checked1432)))
                (appendLowChecks 1436 12 16
                  (appendLowChecks 1436 4 8
                    eightLowFamily2Checked1436
                    (appendLowChecks 1440 4 4
                      eightLowFamily2Checked1440
                      eightLowFamily2Checked1444))
                  (appendLowChecks 1448 8 8
                    (appendLowChecks 1448 4 4
                      eightLowFamily2Checked1448
                      eightLowFamily2Checked1452)
                    (appendLowChecks 1456 4 4
                      eightLowFamily2Checked1456
                      eightLowFamily2Checked1460)))))
            (appendLowChecks 1464 56 56
              (appendLowChecks 1464 28 28
                (appendLowChecks 1464 12 16
                  (appendLowChecks 1464 4 8
                    eightLowFamily2Checked1464
                    (appendLowChecks 1468 4 4
                      eightLowFamily2Checked1468
                      eightLowFamily2Checked1472))
                  (appendLowChecks 1476 8 8
                    (appendLowChecks 1476 4 4
                      eightLowFamily2Checked1476
                      eightLowFamily2Checked1480)
                    (appendLowChecks 1484 4 4
                      eightLowFamily2Checked1484
                      eightLowFamily2Checked1488)))
                (appendLowChecks 1492 12 16
                  (appendLowChecks 1492 4 8
                    eightLowFamily2Checked1492
                    (appendLowChecks 1496 4 4
                      eightLowFamily2Checked1496
                      eightLowFamily2Checked1500))
                  (appendLowChecks 1504 8 8
                    (appendLowChecks 1504 4 4
                      eightLowFamily2Checked1504
                      eightLowFamily2Checked1508)
                    (appendLowChecks 1512 4 4
                      eightLowFamily2Checked1512
                      eightLowFamily2Checked1516))))
              (appendLowChecks 1520 28 28
                (appendLowChecks 1520 12 16
                  (appendLowChecks 1520 4 8
                    eightLowFamily2Checked1520
                    (appendLowChecks 1524 4 4
                      eightLowFamily2Checked1524
                      eightLowFamily2Checked1528))
                  (appendLowChecks 1532 8 8
                    (appendLowChecks 1532 4 4
                      eightLowFamily2Checked1532
                      eightLowFamily2Checked1536)
                    (appendLowChecks 1540 4 4
                      eightLowFamily2Checked1540
                      eightLowFamily2Checked1544)))
                (appendLowChecks 1548 12 16
                  (appendLowChecks 1548 4 8
                    eightLowFamily2Checked1548
                    (appendLowChecks 1552 4 4
                      eightLowFamily2Checked1552
                      eightLowFamily2Checked1556))
                  (appendLowChecks 1560 8 8
                    (appendLowChecks 1560 4 4
                      eightLowFamily2Checked1560
                      eightLowFamily2Checked1564)
                    (appendLowChecks 1568 4 4
                      eightLowFamily2Checked1568
                      eightLowFamily2Checked1572))))))
          (appendLowChecks 1576 112 116
            (appendLowChecks 1576 56 56
              (appendLowChecks 1576 28 28
                (appendLowChecks 1576 12 16
                  (appendLowChecks 1576 4 8
                    eightLowFamily2Checked1576
                    (appendLowChecks 1580 4 4
                      eightLowFamily2Checked1580
                      eightLowFamily2Checked1584))
                  (appendLowChecks 1588 8 8
                    (appendLowChecks 1588 4 4
                      eightLowFamily2Checked1588
                      eightLowFamily2Checked1592)
                    (appendLowChecks 1596 4 4
                      eightLowFamily2Checked1596
                      eightLowFamily2Checked1600)))
                (appendLowChecks 1604 12 16
                  (appendLowChecks 1604 4 8
                    eightLowFamily2Checked1604
                    (appendLowChecks 1608 4 4
                      eightLowFamily2Checked1608
                      eightLowFamily2Checked1612))
                  (appendLowChecks 1616 8 8
                    (appendLowChecks 1616 4 4
                      eightLowFamily2Checked1616
                      eightLowFamily2Checked1620)
                    (appendLowChecks 1624 4 4
                      eightLowFamily2Checked1624
                      eightLowFamily2Checked1628))))
              (appendLowChecks 1632 28 28
                (appendLowChecks 1632 12 16
                  (appendLowChecks 1632 4 8
                    eightLowFamily2Checked1632
                    (appendLowChecks 1636 4 4
                      eightLowFamily2Checked1636
                      eightLowFamily2Checked1640))
                  (appendLowChecks 1644 8 8
                    (appendLowChecks 1644 4 4
                      eightLowFamily2Checked1644
                      eightLowFamily2Checked1648)
                    (appendLowChecks 1652 4 4
                      eightLowFamily2Checked1652
                      eightLowFamily2Checked1656)))
                (appendLowChecks 1660 12 16
                  (appendLowChecks 1660 4 8
                    eightLowFamily2Checked1660
                    (appendLowChecks 1664 4 4
                      eightLowFamily2Checked1664
                      eightLowFamily2Checked1668))
                  (appendLowChecks 1672 8 8
                    (appendLowChecks 1672 4 4
                      eightLowFamily2Checked1672
                      eightLowFamily2Checked1676)
                    (appendLowChecks 1680 4 4
                      eightLowFamily2Checked1680
                      eightLowFamily2Checked1684)))))
            (appendLowChecks 1688 56 60
              (appendLowChecks 1688 28 28
                (appendLowChecks 1688 12 16
                  (appendLowChecks 1688 4 8
                    eightLowFamily2Checked1688
                    (appendLowChecks 1692 4 4
                      eightLowFamily2Checked1692
                      eightLowFamily2Checked1696))
                  (appendLowChecks 1700 8 8
                    (appendLowChecks 1700 4 4
                      eightLowFamily2Checked1700
                      eightLowFamily2Checked1704)
                    (appendLowChecks 1708 4 4
                      eightLowFamily2Checked1708
                      eightLowFamily2Checked1712)))
                (appendLowChecks 1716 12 16
                  (appendLowChecks 1716 4 8
                    eightLowFamily2Checked1716
                    (appendLowChecks 1720 4 4
                      eightLowFamily2Checked1720
                      eightLowFamily2Checked1724))
                  (appendLowChecks 1728 8 8
                    (appendLowChecks 1728 4 4
                      eightLowFamily2Checked1728
                      eightLowFamily2Checked1732)
                    (appendLowChecks 1736 4 4
                      eightLowFamily2Checked1736
                      eightLowFamily2Checked1740))))
              (appendLowChecks 1744 28 32
                (appendLowChecks 1744 12 16
                  (appendLowChecks 1744 4 8
                    eightLowFamily2Checked1744
                    (appendLowChecks 1748 4 4
                      eightLowFamily2Checked1748
                      eightLowFamily2Checked1752))
                  (appendLowChecks 1756 8 8
                    (appendLowChecks 1756 4 4
                      eightLowFamily2Checked1756
                      eightLowFamily2Checked1760)
                    (appendLowChecks 1764 4 4
                      eightLowFamily2Checked1764
                      eightLowFamily2Checked1768)))
                (appendLowChecks 1772 16 16
                  (appendLowChecks 1772 8 8
                    (appendLowChecks 1772 4 4
                      eightLowFamily2Checked1772
                      eightLowFamily2Checked1776)
                    (appendLowChecks 1780 4 4
                      eightLowFamily2Checked1780
                      eightLowFamily2Checked1784))
                  (appendLowChecks 1788 8 8
                    (appendLowChecks 1788 4 4
                      eightLowFamily2Checked1788
                      eightLowFamily2Checked1792)
                    (appendLowChecks 1796 4 4
                      eightLowFamily2Checked1796
                      eightLowFamily2Checked1800)))))))))
    (appendLowChecks 1804 904 903
      (appendLowChecks 1804 452 452
        (appendLowChecks 1804 224 228
          (appendLowChecks 1804 112 112
            (appendLowChecks 1804 56 56
              (appendLowChecks 1804 28 28
                (appendLowChecks 1804 12 16
                  (appendLowChecks 1804 4 8
                    eightLowFamily2Checked1804
                    (appendLowChecks 1808 4 4
                      eightLowFamily2Checked1808
                      eightLowFamily2Checked1812))
                  (appendLowChecks 1816 8 8
                    (appendLowChecks 1816 4 4
                      eightLowFamily2Checked1816
                      eightLowFamily2Checked1820)
                    (appendLowChecks 1824 4 4
                      eightLowFamily2Checked1824
                      eightLowFamily2Checked1828)))
                (appendLowChecks 1832 12 16
                  (appendLowChecks 1832 4 8
                    eightLowFamily2Checked1832
                    (appendLowChecks 1836 4 4
                      eightLowFamily2Checked1836
                      eightLowFamily2Checked1840))
                  (appendLowChecks 1844 8 8
                    (appendLowChecks 1844 4 4
                      eightLowFamily2Checked1844
                      eightLowFamily2Checked1848)
                    (appendLowChecks 1852 4 4
                      eightLowFamily2Checked1852
                      eightLowFamily2Checked1856))))
              (appendLowChecks 1860 28 28
                (appendLowChecks 1860 12 16
                  (appendLowChecks 1860 4 8
                    eightLowFamily2Checked1860
                    (appendLowChecks 1864 4 4
                      eightLowFamily2Checked1864
                      eightLowFamily2Checked1868))
                  (appendLowChecks 1872 8 8
                    (appendLowChecks 1872 4 4
                      eightLowFamily2Checked1872
                      eightLowFamily2Checked1876)
                    (appendLowChecks 1880 4 4
                      eightLowFamily2Checked1880
                      eightLowFamily2Checked1884)))
                (appendLowChecks 1888 12 16
                  (appendLowChecks 1888 4 8
                    eightLowFamily2Checked1888
                    (appendLowChecks 1892 4 4
                      eightLowFamily2Checked1892
                      eightLowFamily2Checked1896))
                  (appendLowChecks 1900 8 8
                    (appendLowChecks 1900 4 4
                      eightLowFamily2Checked1900
                      eightLowFamily2Checked1904)
                    (appendLowChecks 1908 4 4
                      eightLowFamily2Checked1908
                      eightLowFamily2Checked1912)))))
            (appendLowChecks 1916 56 56
              (appendLowChecks 1916 28 28
                (appendLowChecks 1916 12 16
                  (appendLowChecks 1916 4 8
                    eightLowFamily2Checked1916
                    (appendLowChecks 1920 4 4
                      eightLowFamily2Checked1920
                      eightLowFamily2Checked1924))
                  (appendLowChecks 1928 8 8
                    (appendLowChecks 1928 4 4
                      eightLowFamily2Checked1928
                      eightLowFamily2Checked1932)
                    (appendLowChecks 1936 4 4
                      eightLowFamily2Checked1936
                      eightLowFamily2Checked1940)))
                (appendLowChecks 1944 12 16
                  (appendLowChecks 1944 4 8
                    eightLowFamily2Checked1944
                    (appendLowChecks 1948 4 4
                      eightLowFamily2Checked1948
                      eightLowFamily2Checked1952))
                  (appendLowChecks 1956 8 8
                    (appendLowChecks 1956 4 4
                      eightLowFamily2Checked1956
                      eightLowFamily2Checked1960)
                    (appendLowChecks 1964 4 4
                      eightLowFamily2Checked1964
                      eightLowFamily2Checked1968))))
              (appendLowChecks 1972 28 28
                (appendLowChecks 1972 12 16
                  (appendLowChecks 1972 4 8
                    eightLowFamily2Checked1972
                    (appendLowChecks 1976 4 4
                      eightLowFamily2Checked1976
                      eightLowFamily2Checked1980))
                  (appendLowChecks 1984 8 8
                    (appendLowChecks 1984 4 4
                      eightLowFamily2Checked1984
                      eightLowFamily2Checked1988)
                    (appendLowChecks 1992 4 4
                      eightLowFamily2Checked1992
                      eightLowFamily2Checked1996)))
                (appendLowChecks 2000 12 16
                  (appendLowChecks 2000 4 8
                    eightLowFamily2Checked2000
                    (appendLowChecks 2004 4 4
                      eightLowFamily2Checked2004
                      eightLowFamily2Checked2008))
                  (appendLowChecks 2012 8 8
                    (appendLowChecks 2012 4 4
                      eightLowFamily2Checked2012
                      eightLowFamily2Checked2016)
                    (appendLowChecks 2020 4 4
                      eightLowFamily2Checked2020
                      eightLowFamily2Checked2024))))))
          (appendLowChecks 2028 112 116
            (appendLowChecks 2028 56 56
              (appendLowChecks 2028 28 28
                (appendLowChecks 2028 12 16
                  (appendLowChecks 2028 4 8
                    eightLowFamily2Checked2028
                    (appendLowChecks 2032 4 4
                      eightLowFamily2Checked2032
                      eightLowFamily2Checked2036))
                  (appendLowChecks 2040 8 8
                    (appendLowChecks 2040 4 4
                      eightLowFamily2Checked2040
                      eightLowFamily2Checked2044)
                    (appendLowChecks 2048 4 4
                      eightLowFamily2Checked2048
                      eightLowFamily2Checked2052)))
                (appendLowChecks 2056 12 16
                  (appendLowChecks 2056 4 8
                    eightLowFamily2Checked2056
                    (appendLowChecks 2060 4 4
                      eightLowFamily2Checked2060
                      eightLowFamily2Checked2064))
                  (appendLowChecks 2068 8 8
                    (appendLowChecks 2068 4 4
                      eightLowFamily2Checked2068
                      eightLowFamily2Checked2072)
                    (appendLowChecks 2076 4 4
                      eightLowFamily2Checked2076
                      eightLowFamily2Checked2080))))
              (appendLowChecks 2084 28 28
                (appendLowChecks 2084 12 16
                  (appendLowChecks 2084 4 8
                    eightLowFamily2Checked2084
                    (appendLowChecks 2088 4 4
                      eightLowFamily2Checked2088
                      eightLowFamily2Checked2092))
                  (appendLowChecks 2096 8 8
                    (appendLowChecks 2096 4 4
                      eightLowFamily2Checked2096
                      eightLowFamily2Checked2100)
                    (appendLowChecks 2104 4 4
                      eightLowFamily2Checked2104
                      eightLowFamily2Checked2108)))
                (appendLowChecks 2112 12 16
                  (appendLowChecks 2112 4 8
                    eightLowFamily2Checked2112
                    (appendLowChecks 2116 4 4
                      eightLowFamily2Checked2116
                      eightLowFamily2Checked2120))
                  (appendLowChecks 2124 8 8
                    (appendLowChecks 2124 4 4
                      eightLowFamily2Checked2124
                      eightLowFamily2Checked2128)
                    (appendLowChecks 2132 4 4
                      eightLowFamily2Checked2132
                      eightLowFamily2Checked2136)))))
            (appendLowChecks 2140 56 60
              (appendLowChecks 2140 28 28
                (appendLowChecks 2140 12 16
                  (appendLowChecks 2140 4 8
                    eightLowFamily2Checked2140
                    (appendLowChecks 2144 4 4
                      eightLowFamily2Checked2144
                      eightLowFamily2Checked2148))
                  (appendLowChecks 2152 8 8
                    (appendLowChecks 2152 4 4
                      eightLowFamily2Checked2152
                      eightLowFamily2Checked2156)
                    (appendLowChecks 2160 4 4
                      eightLowFamily2Checked2160
                      eightLowFamily2Checked2164)))
                (appendLowChecks 2168 12 16
                  (appendLowChecks 2168 4 8
                    eightLowFamily2Checked2168
                    (appendLowChecks 2172 4 4
                      eightLowFamily2Checked2172
                      eightLowFamily2Checked2176))
                  (appendLowChecks 2180 8 8
                    (appendLowChecks 2180 4 4
                      eightLowFamily2Checked2180
                      eightLowFamily2Checked2184)
                    (appendLowChecks 2188 4 4
                      eightLowFamily2Checked2188
                      eightLowFamily2Checked2192))))
              (appendLowChecks 2196 28 32
                (appendLowChecks 2196 12 16
                  (appendLowChecks 2196 4 8
                    eightLowFamily2Checked2196
                    (appendLowChecks 2200 4 4
                      eightLowFamily2Checked2200
                      eightLowFamily2Checked2204))
                  (appendLowChecks 2208 8 8
                    (appendLowChecks 2208 4 4
                      eightLowFamily2Checked2208
                      eightLowFamily2Checked2212)
                    (appendLowChecks 2216 4 4
                      eightLowFamily2Checked2216
                      eightLowFamily2Checked2220)))
                (appendLowChecks 2224 16 16
                  (appendLowChecks 2224 8 8
                    (appendLowChecks 2224 4 4
                      eightLowFamily2Checked2224
                      eightLowFamily2Checked2228)
                    (appendLowChecks 2232 4 4
                      eightLowFamily2Checked2232
                      eightLowFamily2Checked2236))
                  (appendLowChecks 2240 8 8
                    (appendLowChecks 2240 4 4
                      eightLowFamily2Checked2240
                      eightLowFamily2Checked2244)
                    (appendLowChecks 2248 4 4
                      eightLowFamily2Checked2248
                      eightLowFamily2Checked2252)))))))
        (appendLowChecks 2256 224 228
          (appendLowChecks 2256 112 112
            (appendLowChecks 2256 56 56
              (appendLowChecks 2256 28 28
                (appendLowChecks 2256 12 16
                  (appendLowChecks 2256 4 8
                    eightLowFamily2Checked2256
                    (appendLowChecks 2260 4 4
                      eightLowFamily2Checked2260
                      eightLowFamily2Checked2264))
                  (appendLowChecks 2268 8 8
                    (appendLowChecks 2268 4 4
                      eightLowFamily2Checked2268
                      eightLowFamily2Checked2272)
                    (appendLowChecks 2276 4 4
                      eightLowFamily2Checked2276
                      eightLowFamily2Checked2280)))
                (appendLowChecks 2284 12 16
                  (appendLowChecks 2284 4 8
                    eightLowFamily2Checked2284
                    (appendLowChecks 2288 4 4
                      eightLowFamily2Checked2288
                      eightLowFamily2Checked2292))
                  (appendLowChecks 2296 8 8
                    (appendLowChecks 2296 4 4
                      eightLowFamily2Checked2296
                      eightLowFamily2Checked2300)
                    (appendLowChecks 2304 4 4
                      eightLowFamily2Checked2304
                      eightLowFamily2Checked2308))))
              (appendLowChecks 2312 28 28
                (appendLowChecks 2312 12 16
                  (appendLowChecks 2312 4 8
                    eightLowFamily2Checked2312
                    (appendLowChecks 2316 4 4
                      eightLowFamily2Checked2316
                      eightLowFamily2Checked2320))
                  (appendLowChecks 2324 8 8
                    (appendLowChecks 2324 4 4
                      eightLowFamily2Checked2324
                      eightLowFamily2Checked2328)
                    (appendLowChecks 2332 4 4
                      eightLowFamily2Checked2332
                      eightLowFamily2Checked2336)))
                (appendLowChecks 2340 12 16
                  (appendLowChecks 2340 4 8
                    eightLowFamily2Checked2340
                    (appendLowChecks 2344 4 4
                      eightLowFamily2Checked2344
                      eightLowFamily2Checked2348))
                  (appendLowChecks 2352 8 8
                    (appendLowChecks 2352 4 4
                      eightLowFamily2Checked2352
                      eightLowFamily2Checked2356)
                    (appendLowChecks 2360 4 4
                      eightLowFamily2Checked2360
                      eightLowFamily2Checked2364)))))
            (appendLowChecks 2368 56 56
              (appendLowChecks 2368 28 28
                (appendLowChecks 2368 12 16
                  (appendLowChecks 2368 4 8
                    eightLowFamily2Checked2368
                    (appendLowChecks 2372 4 4
                      eightLowFamily2Checked2372
                      eightLowFamily2Checked2376))
                  (appendLowChecks 2380 8 8
                    (appendLowChecks 2380 4 4
                      eightLowFamily2Checked2380
                      eightLowFamily2Checked2384)
                    (appendLowChecks 2388 4 4
                      eightLowFamily2Checked2388
                      eightLowFamily2Checked2392)))
                (appendLowChecks 2396 12 16
                  (appendLowChecks 2396 4 8
                    eightLowFamily2Checked2396
                    (appendLowChecks 2400 4 4
                      eightLowFamily2Checked2400
                      eightLowFamily2Checked2404))
                  (appendLowChecks 2408 8 8
                    (appendLowChecks 2408 4 4
                      eightLowFamily2Checked2408
                      eightLowFamily2Checked2412)
                    (appendLowChecks 2416 4 4
                      eightLowFamily2Checked2416
                      eightLowFamily2Checked2420))))
              (appendLowChecks 2424 28 28
                (appendLowChecks 2424 12 16
                  (appendLowChecks 2424 4 8
                    eightLowFamily2Checked2424
                    (appendLowChecks 2428 4 4
                      eightLowFamily2Checked2428
                      eightLowFamily2Checked2432))
                  (appendLowChecks 2436 8 8
                    (appendLowChecks 2436 4 4
                      eightLowFamily2Checked2436
                      eightLowFamily2Checked2440)
                    (appendLowChecks 2444 4 4
                      eightLowFamily2Checked2444
                      eightLowFamily2Checked2448)))
                (appendLowChecks 2452 12 16
                  (appendLowChecks 2452 4 8
                    eightLowFamily2Checked2452
                    (appendLowChecks 2456 4 4
                      eightLowFamily2Checked2456
                      eightLowFamily2Checked2460))
                  (appendLowChecks 2464 8 8
                    (appendLowChecks 2464 4 4
                      eightLowFamily2Checked2464
                      eightLowFamily2Checked2468)
                    (appendLowChecks 2472 4 4
                      eightLowFamily2Checked2472
                      eightLowFamily2Checked2476))))))
          (appendLowChecks 2480 112 116
            (appendLowChecks 2480 56 56
              (appendLowChecks 2480 28 28
                (appendLowChecks 2480 12 16
                  (appendLowChecks 2480 4 8
                    eightLowFamily2Checked2480
                    (appendLowChecks 2484 4 4
                      eightLowFamily2Checked2484
                      eightLowFamily2Checked2488))
                  (appendLowChecks 2492 8 8
                    (appendLowChecks 2492 4 4
                      eightLowFamily2Checked2492
                      eightLowFamily2Checked2496)
                    (appendLowChecks 2500 4 4
                      eightLowFamily2Checked2500
                      eightLowFamily2Checked2504)))
                (appendLowChecks 2508 12 16
                  (appendLowChecks 2508 4 8
                    eightLowFamily2Checked2508
                    (appendLowChecks 2512 4 4
                      eightLowFamily2Checked2512
                      eightLowFamily2Checked2516))
                  (appendLowChecks 2520 8 8
                    (appendLowChecks 2520 4 4
                      eightLowFamily2Checked2520
                      eightLowFamily2Checked2524)
                    (appendLowChecks 2528 4 4
                      eightLowFamily2Checked2528
                      eightLowFamily2Checked2532))))
              (appendLowChecks 2536 28 28
                (appendLowChecks 2536 12 16
                  (appendLowChecks 2536 4 8
                    eightLowFamily2Checked2536
                    (appendLowChecks 2540 4 4
                      eightLowFamily2Checked2540
                      eightLowFamily2Checked2544))
                  (appendLowChecks 2548 8 8
                    (appendLowChecks 2548 4 4
                      eightLowFamily2Checked2548
                      eightLowFamily2Checked2552)
                    (appendLowChecks 2556 4 4
                      eightLowFamily2Checked2556
                      eightLowFamily2Checked2560)))
                (appendLowChecks 2564 12 16
                  (appendLowChecks 2564 4 8
                    eightLowFamily2Checked2564
                    (appendLowChecks 2568 4 4
                      eightLowFamily2Checked2568
                      eightLowFamily2Checked2572))
                  (appendLowChecks 2576 8 8
                    (appendLowChecks 2576 4 4
                      eightLowFamily2Checked2576
                      eightLowFamily2Checked2580)
                    (appendLowChecks 2584 4 4
                      eightLowFamily2Checked2584
                      eightLowFamily2Checked2588)))))
            (appendLowChecks 2592 56 60
              (appendLowChecks 2592 28 28
                (appendLowChecks 2592 12 16
                  (appendLowChecks 2592 4 8
                    eightLowFamily2Checked2592
                    (appendLowChecks 2596 4 4
                      eightLowFamily2Checked2596
                      eightLowFamily2Checked2600))
                  (appendLowChecks 2604 8 8
                    (appendLowChecks 2604 4 4
                      eightLowFamily2Checked2604
                      eightLowFamily2Checked2608)
                    (appendLowChecks 2612 4 4
                      eightLowFamily2Checked2612
                      eightLowFamily2Checked2616)))
                (appendLowChecks 2620 12 16
                  (appendLowChecks 2620 4 8
                    eightLowFamily2Checked2620
                    (appendLowChecks 2624 4 4
                      eightLowFamily2Checked2624
                      eightLowFamily2Checked2628))
                  (appendLowChecks 2632 8 8
                    (appendLowChecks 2632 4 4
                      eightLowFamily2Checked2632
                      eightLowFamily2Checked2636)
                    (appendLowChecks 2640 4 4
                      eightLowFamily2Checked2640
                      eightLowFamily2Checked2644))))
              (appendLowChecks 2648 28 32
                (appendLowChecks 2648 12 16
                  (appendLowChecks 2648 4 8
                    eightLowFamily2Checked2648
                    (appendLowChecks 2652 4 4
                      eightLowFamily2Checked2652
                      eightLowFamily2Checked2656))
                  (appendLowChecks 2660 8 8
                    (appendLowChecks 2660 4 4
                      eightLowFamily2Checked2660
                      eightLowFamily2Checked2664)
                    (appendLowChecks 2668 4 4
                      eightLowFamily2Checked2668
                      eightLowFamily2Checked2672)))
                (appendLowChecks 2676 16 16
                  (appendLowChecks 2676 8 8
                    (appendLowChecks 2676 4 4
                      eightLowFamily2Checked2676
                      eightLowFamily2Checked2680)
                    (appendLowChecks 2684 4 4
                      eightLowFamily2Checked2684
                      eightLowFamily2Checked2688))
                  (appendLowChecks 2692 8 8
                    (appendLowChecks 2692 4 4
                      eightLowFamily2Checked2692
                      eightLowFamily2Checked2696)
                    (appendLowChecks 2700 4 4
                      eightLowFamily2Checked2700
                      eightLowFamily2Checked2704))))))))
      (appendLowChecks 2708 452 451
        (appendLowChecks 2708 224 228
          (appendLowChecks 2708 112 112
            (appendLowChecks 2708 56 56
              (appendLowChecks 2708 28 28
                (appendLowChecks 2708 12 16
                  (appendLowChecks 2708 4 8
                    eightLowFamily2Checked2708
                    (appendLowChecks 2712 4 4
                      eightLowFamily2Checked2712
                      eightLowFamily2Checked2716))
                  (appendLowChecks 2720 8 8
                    (appendLowChecks 2720 4 4
                      eightLowFamily2Checked2720
                      eightLowFamily2Checked2724)
                    (appendLowChecks 2728 4 4
                      eightLowFamily2Checked2728
                      eightLowFamily2Checked2732)))
                (appendLowChecks 2736 12 16
                  (appendLowChecks 2736 4 8
                    eightLowFamily2Checked2736
                    (appendLowChecks 2740 4 4
                      eightLowFamily2Checked2740
                      eightLowFamily2Checked2744))
                  (appendLowChecks 2748 8 8
                    (appendLowChecks 2748 4 4
                      eightLowFamily2Checked2748
                      eightLowFamily2Checked2752)
                    (appendLowChecks 2756 4 4
                      eightLowFamily2Checked2756
                      eightLowFamily2Checked2760))))
              (appendLowChecks 2764 28 28
                (appendLowChecks 2764 12 16
                  (appendLowChecks 2764 4 8
                    eightLowFamily2Checked2764
                    (appendLowChecks 2768 4 4
                      eightLowFamily2Checked2768
                      eightLowFamily2Checked2772))
                  (appendLowChecks 2776 8 8
                    (appendLowChecks 2776 4 4
                      eightLowFamily2Checked2776
                      eightLowFamily2Checked2780)
                    (appendLowChecks 2784 4 4
                      eightLowFamily2Checked2784
                      eightLowFamily2Checked2788)))
                (appendLowChecks 2792 12 16
                  (appendLowChecks 2792 4 8
                    eightLowFamily2Checked2792
                    (appendLowChecks 2796 4 4
                      eightLowFamily2Checked2796
                      eightLowFamily2Checked2800))
                  (appendLowChecks 2804 8 8
                    (appendLowChecks 2804 4 4
                      eightLowFamily2Checked2804
                      eightLowFamily2Checked2808)
                    (appendLowChecks 2812 4 4
                      eightLowFamily2Checked2812
                      eightLowFamily2Checked2816)))))
            (appendLowChecks 2820 56 56
              (appendLowChecks 2820 28 28
                (appendLowChecks 2820 12 16
                  (appendLowChecks 2820 4 8
                    eightLowFamily2Checked2820
                    (appendLowChecks 2824 4 4
                      eightLowFamily2Checked2824
                      eightLowFamily2Checked2828))
                  (appendLowChecks 2832 8 8
                    (appendLowChecks 2832 4 4
                      eightLowFamily2Checked2832
                      eightLowFamily2Checked2836)
                    (appendLowChecks 2840 4 4
                      eightLowFamily2Checked2840
                      eightLowFamily2Checked2844)))
                (appendLowChecks 2848 12 16
                  (appendLowChecks 2848 4 8
                    eightLowFamily2Checked2848
                    (appendLowChecks 2852 4 4
                      eightLowFamily2Checked2852
                      eightLowFamily2Checked2856))
                  (appendLowChecks 2860 8 8
                    (appendLowChecks 2860 4 4
                      eightLowFamily2Checked2860
                      eightLowFamily2Checked2864)
                    (appendLowChecks 2868 4 4
                      eightLowFamily2Checked2868
                      eightLowFamily2Checked2872))))
              (appendLowChecks 2876 28 28
                (appendLowChecks 2876 12 16
                  (appendLowChecks 2876 4 8
                    eightLowFamily2Checked2876
                    (appendLowChecks 2880 4 4
                      eightLowFamily2Checked2880
                      eightLowFamily2Checked2884))
                  (appendLowChecks 2888 8 8
                    (appendLowChecks 2888 4 4
                      eightLowFamily2Checked2888
                      eightLowFamily2Checked2892)
                    (appendLowChecks 2896 4 4
                      eightLowFamily2Checked2896
                      eightLowFamily2Checked2900)))
                (appendLowChecks 2904 12 16
                  (appendLowChecks 2904 4 8
                    eightLowFamily2Checked2904
                    (appendLowChecks 2908 4 4
                      eightLowFamily2Checked2908
                      eightLowFamily2Checked2912))
                  (appendLowChecks 2916 8 8
                    (appendLowChecks 2916 4 4
                      eightLowFamily2Checked2916
                      eightLowFamily2Checked2920)
                    (appendLowChecks 2924 4 4
                      eightLowFamily2Checked2924
                      eightLowFamily2Checked2928))))))
          (appendLowChecks 2932 112 116
            (appendLowChecks 2932 56 56
              (appendLowChecks 2932 28 28
                (appendLowChecks 2932 12 16
                  (appendLowChecks 2932 4 8
                    eightLowFamily2Checked2932
                    (appendLowChecks 2936 4 4
                      eightLowFamily2Checked2936
                      eightLowFamily2Checked2940))
                  (appendLowChecks 2944 8 8
                    (appendLowChecks 2944 4 4
                      eightLowFamily2Checked2944
                      eightLowFamily2Checked2948)
                    (appendLowChecks 2952 4 4
                      eightLowFamily2Checked2952
                      eightLowFamily2Checked2956)))
                (appendLowChecks 2960 12 16
                  (appendLowChecks 2960 4 8
                    eightLowFamily2Checked2960
                    (appendLowChecks 2964 4 4
                      eightLowFamily2Checked2964
                      eightLowFamily2Checked2968))
                  (appendLowChecks 2972 8 8
                    (appendLowChecks 2972 4 4
                      eightLowFamily2Checked2972
                      eightLowFamily2Checked2976)
                    (appendLowChecks 2980 4 4
                      eightLowFamily2Checked2980
                      eightLowFamily2Checked2984))))
              (appendLowChecks 2988 28 28
                (appendLowChecks 2988 12 16
                  (appendLowChecks 2988 4 8
                    eightLowFamily2Checked2988
                    (appendLowChecks 2992 4 4
                      eightLowFamily2Checked2992
                      eightLowFamily2Checked2996))
                  (appendLowChecks 3000 8 8
                    (appendLowChecks 3000 4 4
                      eightLowFamily2Checked3000
                      eightLowFamily2Checked3004)
                    (appendLowChecks 3008 4 4
                      eightLowFamily2Checked3008
                      eightLowFamily2Checked3012)))
                (appendLowChecks 3016 12 16
                  (appendLowChecks 3016 4 8
                    eightLowFamily2Checked3016
                    (appendLowChecks 3020 4 4
                      eightLowFamily2Checked3020
                      eightLowFamily2Checked3024))
                  (appendLowChecks 3028 8 8
                    (appendLowChecks 3028 4 4
                      eightLowFamily2Checked3028
                      eightLowFamily2Checked3032)
                    (appendLowChecks 3036 4 4
                      eightLowFamily2Checked3036
                      eightLowFamily2Checked3040)))))
            (appendLowChecks 3044 56 60
              (appendLowChecks 3044 28 28
                (appendLowChecks 3044 12 16
                  (appendLowChecks 3044 4 8
                    eightLowFamily2Checked3044
                    (appendLowChecks 3048 4 4
                      eightLowFamily2Checked3048
                      eightLowFamily2Checked3052))
                  (appendLowChecks 3056 8 8
                    (appendLowChecks 3056 4 4
                      eightLowFamily2Checked3056
                      eightLowFamily2Checked3060)
                    (appendLowChecks 3064 4 4
                      eightLowFamily2Checked3064
                      eightLowFamily2Checked3068)))
                (appendLowChecks 3072 12 16
                  (appendLowChecks 3072 4 8
                    eightLowFamily2Checked3072
                    (appendLowChecks 3076 4 4
                      eightLowFamily2Checked3076
                      eightLowFamily2Checked3080))
                  (appendLowChecks 3084 8 8
                    (appendLowChecks 3084 4 4
                      eightLowFamily2Checked3084
                      eightLowFamily2Checked3088)
                    (appendLowChecks 3092 4 4
                      eightLowFamily2Checked3092
                      eightLowFamily2Checked3096))))
              (appendLowChecks 3100 28 32
                (appendLowChecks 3100 12 16
                  (appendLowChecks 3100 4 8
                    eightLowFamily2Checked3100
                    (appendLowChecks 3104 4 4
                      eightLowFamily2Checked3104
                      eightLowFamily2Checked3108))
                  (appendLowChecks 3112 8 8
                    (appendLowChecks 3112 4 4
                      eightLowFamily2Checked3112
                      eightLowFamily2Checked3116)
                    (appendLowChecks 3120 4 4
                      eightLowFamily2Checked3120
                      eightLowFamily2Checked3124)))
                (appendLowChecks 3128 16 16
                  (appendLowChecks 3128 8 8
                    (appendLowChecks 3128 4 4
                      eightLowFamily2Checked3128
                      eightLowFamily2Checked3132)
                    (appendLowChecks 3136 4 4
                      eightLowFamily2Checked3136
                      eightLowFamily2Checked3140))
                  (appendLowChecks 3144 8 8
                    (appendLowChecks 3144 4 4
                      eightLowFamily2Checked3144
                      eightLowFamily2Checked3148)
                    (appendLowChecks 3152 4 4
                      eightLowFamily2Checked3152
                      eightLowFamily2Checked3156)))))))
        (appendLowChecks 3160 224 227
          (appendLowChecks 3160 112 112
            (appendLowChecks 3160 56 56
              (appendLowChecks 3160 28 28
                (appendLowChecks 3160 12 16
                  (appendLowChecks 3160 4 8
                    eightLowFamily2Checked3160
                    (appendLowChecks 3164 4 4
                      eightLowFamily2Checked3164
                      eightLowFamily2Checked3168))
                  (appendLowChecks 3172 8 8
                    (appendLowChecks 3172 4 4
                      eightLowFamily2Checked3172
                      eightLowFamily2Checked3176)
                    (appendLowChecks 3180 4 4
                      eightLowFamily2Checked3180
                      eightLowFamily2Checked3184)))
                (appendLowChecks 3188 12 16
                  (appendLowChecks 3188 4 8
                    eightLowFamily2Checked3188
                    (appendLowChecks 3192 4 4
                      eightLowFamily2Checked3192
                      eightLowFamily2Checked3196))
                  (appendLowChecks 3200 8 8
                    (appendLowChecks 3200 4 4
                      eightLowFamily2Checked3200
                      eightLowFamily2Checked3204)
                    (appendLowChecks 3208 4 4
                      eightLowFamily2Checked3208
                      eightLowFamily2Checked3212))))
              (appendLowChecks 3216 28 28
                (appendLowChecks 3216 12 16
                  (appendLowChecks 3216 4 8
                    eightLowFamily2Checked3216
                    (appendLowChecks 3220 4 4
                      eightLowFamily2Checked3220
                      eightLowFamily2Checked3224))
                  (appendLowChecks 3228 8 8
                    (appendLowChecks 3228 4 4
                      eightLowFamily2Checked3228
                      eightLowFamily2Checked3232)
                    (appendLowChecks 3236 4 4
                      eightLowFamily2Checked3236
                      eightLowFamily2Checked3240)))
                (appendLowChecks 3244 12 16
                  (appendLowChecks 3244 4 8
                    eightLowFamily2Checked3244
                    (appendLowChecks 3248 4 4
                      eightLowFamily2Checked3248
                      eightLowFamily2Checked3252))
                  (appendLowChecks 3256 8 8
                    (appendLowChecks 3256 4 4
                      eightLowFamily2Checked3256
                      eightLowFamily2Checked3260)
                    (appendLowChecks 3264 4 4
                      eightLowFamily2Checked3264
                      eightLowFamily2Checked3268)))))
            (appendLowChecks 3272 56 56
              (appendLowChecks 3272 28 28
                (appendLowChecks 3272 12 16
                  (appendLowChecks 3272 4 8
                    eightLowFamily2Checked3272
                    (appendLowChecks 3276 4 4
                      eightLowFamily2Checked3276
                      eightLowFamily2Checked3280))
                  (appendLowChecks 3284 8 8
                    (appendLowChecks 3284 4 4
                      eightLowFamily2Checked3284
                      eightLowFamily2Checked3288)
                    (appendLowChecks 3292 4 4
                      eightLowFamily2Checked3292
                      eightLowFamily2Checked3296)))
                (appendLowChecks 3300 12 16
                  (appendLowChecks 3300 4 8
                    eightLowFamily2Checked3300
                    (appendLowChecks 3304 4 4
                      eightLowFamily2Checked3304
                      eightLowFamily2Checked3308))
                  (appendLowChecks 3312 8 8
                    (appendLowChecks 3312 4 4
                      eightLowFamily2Checked3312
                      eightLowFamily2Checked3316)
                    (appendLowChecks 3320 4 4
                      eightLowFamily2Checked3320
                      eightLowFamily2Checked3324))))
              (appendLowChecks 3328 28 28
                (appendLowChecks 3328 12 16
                  (appendLowChecks 3328 4 8
                    eightLowFamily2Checked3328
                    (appendLowChecks 3332 4 4
                      eightLowFamily2Checked3332
                      eightLowFamily2Checked3336))
                  (appendLowChecks 3340 8 8
                    (appendLowChecks 3340 4 4
                      eightLowFamily2Checked3340
                      eightLowFamily2Checked3344)
                    (appendLowChecks 3348 4 4
                      eightLowFamily2Checked3348
                      eightLowFamily2Checked3352)))
                (appendLowChecks 3356 12 16
                  (appendLowChecks 3356 4 8
                    eightLowFamily2Checked3356
                    (appendLowChecks 3360 4 4
                      eightLowFamily2Checked3360
                      eightLowFamily2Checked3364))
                  (appendLowChecks 3368 8 8
                    (appendLowChecks 3368 4 4
                      eightLowFamily2Checked3368
                      eightLowFamily2Checked3372)
                    (appendLowChecks 3376 4 4
                      eightLowFamily2Checked3376
                      eightLowFamily2Checked3380))))))
          (appendLowChecks 3384 112 115
            (appendLowChecks 3384 56 56
              (appendLowChecks 3384 28 28
                (appendLowChecks 3384 12 16
                  (appendLowChecks 3384 4 8
                    eightLowFamily2Checked3384
                    (appendLowChecks 3388 4 4
                      eightLowFamily2Checked3388
                      eightLowFamily2Checked3392))
                  (appendLowChecks 3396 8 8
                    (appendLowChecks 3396 4 4
                      eightLowFamily2Checked3396
                      eightLowFamily2Checked3400)
                    (appendLowChecks 3404 4 4
                      eightLowFamily2Checked3404
                      eightLowFamily2Checked3408)))
                (appendLowChecks 3412 12 16
                  (appendLowChecks 3412 4 8
                    eightLowFamily2Checked3412
                    (appendLowChecks 3416 4 4
                      eightLowFamily2Checked3416
                      eightLowFamily2Checked3420))
                  (appendLowChecks 3424 8 8
                    (appendLowChecks 3424 4 4
                      eightLowFamily2Checked3424
                      eightLowFamily2Checked3428)
                    (appendLowChecks 3432 4 4
                      eightLowFamily2Checked3432
                      eightLowFamily2Checked3436))))
              (appendLowChecks 3440 28 28
                (appendLowChecks 3440 12 16
                  (appendLowChecks 3440 4 8
                    eightLowFamily2Checked3440
                    (appendLowChecks 3444 4 4
                      eightLowFamily2Checked3444
                      eightLowFamily2Checked3448))
                  (appendLowChecks 3452 8 8
                    (appendLowChecks 3452 4 4
                      eightLowFamily2Checked3452
                      eightLowFamily2Checked3456)
                    (appendLowChecks 3460 4 4
                      eightLowFamily2Checked3460
                      eightLowFamily2Checked3464)))
                (appendLowChecks 3468 12 16
                  (appendLowChecks 3468 4 8
                    eightLowFamily2Checked3468
                    (appendLowChecks 3472 4 4
                      eightLowFamily2Checked3472
                      eightLowFamily2Checked3476))
                  (appendLowChecks 3480 8 8
                    (appendLowChecks 3480 4 4
                      eightLowFamily2Checked3480
                      eightLowFamily2Checked3484)
                    (appendLowChecks 3488 4 4
                      eightLowFamily2Checked3488
                      eightLowFamily2Checked3492)))))
            (appendLowChecks 3496 56 59
              (appendLowChecks 3496 28 28
                (appendLowChecks 3496 12 16
                  (appendLowChecks 3496 4 8
                    eightLowFamily2Checked3496
                    (appendLowChecks 3500 4 4
                      eightLowFamily2Checked3500
                      eightLowFamily2Checked3504))
                  (appendLowChecks 3508 8 8
                    (appendLowChecks 3508 4 4
                      eightLowFamily2Checked3508
                      eightLowFamily2Checked3512)
                    (appendLowChecks 3516 4 4
                      eightLowFamily2Checked3516
                      eightLowFamily2Checked3520)))
                (appendLowChecks 3524 12 16
                  (appendLowChecks 3524 4 8
                    eightLowFamily2Checked3524
                    (appendLowChecks 3528 4 4
                      eightLowFamily2Checked3528
                      eightLowFamily2Checked3532))
                  (appendLowChecks 3536 8 8
                    (appendLowChecks 3536 4 4
                      eightLowFamily2Checked3536
                      eightLowFamily2Checked3540)
                    (appendLowChecks 3544 4 4
                      eightLowFamily2Checked3544
                      eightLowFamily2Checked3548))))
              (appendLowChecks 3552 28 31
                (appendLowChecks 3552 12 16
                  (appendLowChecks 3552 4 8
                    eightLowFamily2Checked3552
                    (appendLowChecks 3556 4 4
                      eightLowFamily2Checked3556
                      eightLowFamily2Checked3560))
                  (appendLowChecks 3564 8 8
                    (appendLowChecks 3564 4 4
                      eightLowFamily2Checked3564
                      eightLowFamily2Checked3568)
                    (appendLowChecks 3572 4 4
                      eightLowFamily2Checked3572
                      eightLowFamily2Checked3576)))
                (appendLowChecks 3580 16 15
                  (appendLowChecks 3580 8 8
                    (appendLowChecks 3580 4 4
                      eightLowFamily2Checked3580
                      eightLowFamily2Checked3584)
                    (appendLowChecks 3588 4 4
                      eightLowFamily2Checked3588
                      eightLowFamily2Checked3592))
                  (appendLowChecks 3596 8 7
                    (appendLowChecks 3596 4 4
                      eightLowFamily2Checked3596
                      eightLowFamily2Checked3600)
                    (appendLowChecks 3604 4 3
                      eightLowFamily2Checked3604
                      eightLowFamily2Checked3608))))))))))

set_option maxHeartbeats 0 in
theorem depthEightLowFamily2 (n : ℕ) (member : eightLowTarget2.getLsbD n = true) :
    ¬ diameterAtMost n 8 := by
  obtain ⟨lo, hi⟩ := eightLowTarget2_bounds n member
  exact depthEightLowFamily2OfChecks allLowChecks n lo hi member

end OMA.S_oeis_a383586
