import DepthEightLowFamily0Prefix3840
import DepthEightLowFamily0Batch120
import DepthEightLowFamily0Batch121
import DepthEightLowFamily0Batch122
import DepthEightLowFamily0Batch123
import DepthEightLowFamily0Batch124
import DepthEightLowFamily0Batch125
import DepthEightLowFamily0Batch126
import DepthEightLowFamily0Batch127
import DepthEightLowFamily0Batch128
import DepthEightLowFamily0Batch129
import DepthEightLowFamily0Batch130
import DepthEightLowFamily0Batch131
import DepthEightLowFamily0Batch132
import DepthEightLowFamily0Batch133

namespace OMA.S_oeis_a383586

private theorem appendLowChecks (start left right : ℕ)
    (first : (List.range' start left).all eightLowNodeChecked0 = true)
    (second : (List.range' (start + left) right).all eightLowNodeChecked0 = true) :
    (List.range' start (left + right)).all eightLowNodeChecked0 = true := by
  simp only [← List.range'_append_1, List.all_append, first, second, Bool.and_true]

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem allLowChecks : (List.range' 0 4259).all eightLowNodeChecked0 = true :=
  appendLowChecks 0 3840 419 eightLowFamily0Prefix3840
  (appendLowChecks 3840 208 211
  (appendLowChecks 3840 104 104
  (appendLowChecks 3840 52 52
  (appendLowChecks 3840 24 28
  (appendLowChecks 3840 12 12
  (appendLowChecks 3840 4 8
  eightLowFamily0Checked3840
  (appendLowChecks 3844 4 4
  eightLowFamily0Checked3844
  eightLowFamily0Checked3848))
  (appendLowChecks 3852 4 8
  eightLowFamily0Checked3852
  (appendLowChecks 3856 4 4
  eightLowFamily0Checked3856
  eightLowFamily0Checked3860)))
  (appendLowChecks 3864 12 16
  (appendLowChecks 3864 4 8
  eightLowFamily0Checked3864
  (appendLowChecks 3868 4 4
  eightLowFamily0Checked3868
  eightLowFamily0Checked3872))
  (appendLowChecks 3876 8 8
  (appendLowChecks 3876 4 4
  eightLowFamily0Checked3876
  eightLowFamily0Checked3880)
  (appendLowChecks 3884 4 4
  eightLowFamily0Checked3884
  eightLowFamily0Checked3888))))
  (appendLowChecks 3892 24 28
  (appendLowChecks 3892 12 12
  (appendLowChecks 3892 4 8
  eightLowFamily0Checked3892
  (appendLowChecks 3896 4 4
  eightLowFamily0Checked3896
  eightLowFamily0Checked3900))
  (appendLowChecks 3904 4 8
  eightLowFamily0Checked3904
  (appendLowChecks 3908 4 4
  eightLowFamily0Checked3908
  eightLowFamily0Checked3912)))
  (appendLowChecks 3916 12 16
  (appendLowChecks 3916 4 8
  eightLowFamily0Checked3916
  (appendLowChecks 3920 4 4
  eightLowFamily0Checked3920
  eightLowFamily0Checked3924))
  (appendLowChecks 3928 8 8
  (appendLowChecks 3928 4 4
  eightLowFamily0Checked3928
  eightLowFamily0Checked3932)
  (appendLowChecks 3936 4 4
  eightLowFamily0Checked3936
  eightLowFamily0Checked3940)))))
  (appendLowChecks 3944 52 52
  (appendLowChecks 3944 24 28
  (appendLowChecks 3944 12 12
  (appendLowChecks 3944 4 8
  eightLowFamily0Checked3944
  (appendLowChecks 3948 4 4
  eightLowFamily0Checked3948
  eightLowFamily0Checked3952))
  (appendLowChecks 3956 4 8
  eightLowFamily0Checked3956
  (appendLowChecks 3960 4 4
  eightLowFamily0Checked3960
  eightLowFamily0Checked3964)))
  (appendLowChecks 3968 12 16
  (appendLowChecks 3968 4 8
  eightLowFamily0Checked3968
  (appendLowChecks 3972 4 4
  eightLowFamily0Checked3972
  eightLowFamily0Checked3976))
  (appendLowChecks 3980 8 8
  (appendLowChecks 3980 4 4
  eightLowFamily0Checked3980
  eightLowFamily0Checked3984)
  (appendLowChecks 3988 4 4
  eightLowFamily0Checked3988
  eightLowFamily0Checked3992))))
  (appendLowChecks 3996 24 28
  (appendLowChecks 3996 12 12
  (appendLowChecks 3996 4 8
  eightLowFamily0Checked3996
  (appendLowChecks 4000 4 4
  eightLowFamily0Checked4000
  eightLowFamily0Checked4004))
  (appendLowChecks 4008 4 8
  eightLowFamily0Checked4008
  (appendLowChecks 4012 4 4
  eightLowFamily0Checked4012
  eightLowFamily0Checked4016)))
  (appendLowChecks 4020 12 16
  (appendLowChecks 4020 4 8
  eightLowFamily0Checked4020
  (appendLowChecks 4024 4 4
  eightLowFamily0Checked4024
  eightLowFamily0Checked4028))
  (appendLowChecks 4032 8 8
  (appendLowChecks 4032 4 4
  eightLowFamily0Checked4032
  eightLowFamily0Checked4036)
  (appendLowChecks 4040 4 4
  eightLowFamily0Checked4040
  eightLowFamily0Checked4044))))))
  (appendLowChecks 4048 104 107
  (appendLowChecks 4048 52 52
  (appendLowChecks 4048 24 28
  (appendLowChecks 4048 12 12
  (appendLowChecks 4048 4 8
  eightLowFamily0Checked4048
  (appendLowChecks 4052 4 4
  eightLowFamily0Checked4052
  eightLowFamily0Checked4056))
  (appendLowChecks 4060 4 8
  eightLowFamily0Checked4060
  (appendLowChecks 4064 4 4
  eightLowFamily0Checked4064
  eightLowFamily0Checked4068)))
  (appendLowChecks 4072 12 16
  (appendLowChecks 4072 4 8
  eightLowFamily0Checked4072
  (appendLowChecks 4076 4 4
  eightLowFamily0Checked4076
  eightLowFamily0Checked4080))
  (appendLowChecks 4084 8 8
  (appendLowChecks 4084 4 4
  eightLowFamily0Checked4084
  eightLowFamily0Checked4088)
  (appendLowChecks 4092 4 4
  eightLowFamily0Checked4092
  eightLowFamily0Checked4096))))
  (appendLowChecks 4100 24 28
  (appendLowChecks 4100 12 12
  (appendLowChecks 4100 4 8
  eightLowFamily0Checked4100
  (appendLowChecks 4104 4 4
  eightLowFamily0Checked4104
  eightLowFamily0Checked4108))
  (appendLowChecks 4112 4 8
  eightLowFamily0Checked4112
  (appendLowChecks 4116 4 4
  eightLowFamily0Checked4116
  eightLowFamily0Checked4120)))
  (appendLowChecks 4124 12 16
  (appendLowChecks 4124 4 8
  eightLowFamily0Checked4124
  (appendLowChecks 4128 4 4
  eightLowFamily0Checked4128
  eightLowFamily0Checked4132))
  (appendLowChecks 4136 8 8
  (appendLowChecks 4136 4 4
  eightLowFamily0Checked4136
  eightLowFamily0Checked4140)
  (appendLowChecks 4144 4 4
  eightLowFamily0Checked4144
  eightLowFamily0Checked4148)))))
  (appendLowChecks 4152 52 55
  (appendLowChecks 4152 24 28
  (appendLowChecks 4152 12 12
  (appendLowChecks 4152 4 8
  eightLowFamily0Checked4152
  (appendLowChecks 4156 4 4
  eightLowFamily0Checked4156
  eightLowFamily0Checked4160))
  (appendLowChecks 4164 4 8
  eightLowFamily0Checked4164
  (appendLowChecks 4168 4 4
  eightLowFamily0Checked4168
  eightLowFamily0Checked4172)))
  (appendLowChecks 4176 12 16
  (appendLowChecks 4176 4 8
  eightLowFamily0Checked4176
  (appendLowChecks 4180 4 4
  eightLowFamily0Checked4180
  eightLowFamily0Checked4184))
  (appendLowChecks 4188 8 8
  (appendLowChecks 4188 4 4
  eightLowFamily0Checked4188
  eightLowFamily0Checked4192)
  (appendLowChecks 4196 4 4
  eightLowFamily0Checked4196
  eightLowFamily0Checked4200))))
  (appendLowChecks 4204 28 27
  (appendLowChecks 4204 12 16
  (appendLowChecks 4204 4 8
  eightLowFamily0Checked4204
  (appendLowChecks 4208 4 4
  eightLowFamily0Checked4208
  eightLowFamily0Checked4212))
  (appendLowChecks 4216 8 8
  (appendLowChecks 4216 4 4
  eightLowFamily0Checked4216
  eightLowFamily0Checked4220)
  (appendLowChecks 4224 4 4
  eightLowFamily0Checked4224
  eightLowFamily0Checked4228)))
  (appendLowChecks 4232 12 15
  (appendLowChecks 4232 4 8
  eightLowFamily0Checked4232
  (appendLowChecks 4236 4 4
  eightLowFamily0Checked4236
  eightLowFamily0Checked4240))
  (appendLowChecks 4244 8 7
  (appendLowChecks 4244 4 4
  eightLowFamily0Checked4244
  eightLowFamily0Checked4248)
  (appendLowChecks 4252 4 3
  eightLowFamily0Checked4252
  eightLowFamily0Checked4256)))))))

set_option maxHeartbeats 0 in
theorem depthEightLowFamily0 (n : ℕ) (member : eightLowTarget0.getLsbD n = true) :
    ¬ diameterAtMost n 8 := by
  obtain ⟨lo, hi⟩ := eightLowTarget0_bounds n member
  exact depthEightLowFamily0OfChecks allLowChecks n lo hi member

end OMA.S_oeis_a383586
