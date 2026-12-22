import ExchangeScalar

/-! Exact rational witnesses. Each step checks three spatial enlargements
and one temporal doubling. No floating point numbers enter the proof. -/
namespace YangMills.PurityGap.Exchange
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem cert369 : Certificate (1/369) 1 := by
  have h0 : Chain (1/369) 0 (9986431/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/369) 1 (9998783/10000000) :=
    .step (9972843/10000000) (9945611/10000000) (9890916/10000000) h0 (by norm_num [Q])
  exact ⟨_, h1, by norm_num⟩

#print axioms cert369

theorem cert115 : Certificate (1/115) 2 := by
  have h0 : Chain (1/115) 0 (9956331/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/115) 1 (9986455/10000000) :=
    .step (9912466/10000000) (9824124/10000000) (9644802/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/115) 2 (9998788/10000000) :=
    .step (9972891/10000000) (9945707/10000000) (9891109/10000000) h1 (by norm_num [Q])
  exact ⟨_, h2, by norm_num⟩

#print axioms cert115

theorem cert67 : Certificate (1/67) 3 := by
  have h0 : Chain (1/67) 0 (9924807/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/67) 1 (9956482/10000000) :=
    .step (9849022/10000000) (9695544/10000000) (9379881/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/67) 2 (9986553/10000000) :=
    .step (9912769/10000000) (9824735/10000000) (9646050/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/67) 3 (9998805/10000000) :=
    .step (9973087/10000000) (9946100/10000000) (9891899/10000000) h2 (by norm_num [Q])
  exact ⟨_, h3, by norm_num⟩

#print axioms cert67

theorem cert53 : Certificate (1/53) 4 := by
  have h0 : Chain (1/53) 0 (9904753/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/53) 1 (9926323/10000000) :=
    .step (9808544/10000000) (9612965/10000000) (9206804/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/53) 2 (9958385/10000000) :=
    .step (9852078/10000000) (9701761/10000000) (9392811/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/53) 3 (9987761/10000000) :=
    .step (9916592/10000000) (9832452/10000000) (9661793/10000000) h2 (by norm_num [Q])
  have h4 : Chain (1/53) 4 (9999013/10000000) :=
    .step (9975506/10000000) (9950951/10000000) (9901654/10000000) h3 (by norm_num [Q])
  exact ⟨_, h4, by norm_num⟩

#print axioms cert53

theorem cert48 : Certificate (1/48) 5 := by
  have h0 : Chain (1/48) 0 (9894725/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/48) 1 (9907465/10000000) :=
    .step (9788268/10000000) (9571428/10000000) (9118738/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/48) 2 (9930971/10000000) :=
    .step (9814024/10000000) (9624171/10000000) (9230442/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/48) 3 (9963910/10000000) :=
    .step (9861445/10000000) (9720801/10000000) (9432330/10000000) h2 (by norm_num [Q])
  have h4 : Chain (1/48) 4 (9990919/10000000) :=
    .step (9927686/10000000) (9854825/10000000) (9707347/10000000) h3 (by norm_num [Q])
  have h5 : Chain (1/48) 5 (9999460/10000000) :=
    .step (9981829/10000000) (9963624/10000000) (9927112/10000000) h4 (by norm_num [Q])
  exact ⟨_, h5, by norm_num⟩

#print axioms cert48

theorem cert46 : Certificate (1/46) 6 := by
  have h0 : Chain (1/46) 0 (9890096/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/46) 1 (9897831/10000000) :=
    .step (9778900/10000000) (9552197/10000000) (9077715/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/46) 2 (9913595/10000000) :=
    .step (9794551/10000000) (9584312/10000000) (9146132/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/46) 3 (9940802/10000000) :=
    .step (9826403/10000000) (9649454/10000000) (9283595/10000000) h2 (by norm_num [Q])
  have h4 : Chain (1/46) 4 (9974119/10000000) :=
    .step (9881240/10000000) (9760963/10000000) (9515302/10000000) h3 (by norm_num [Q])
  have h5 : Chain (1/46) 5 (9995444/10000000) :=
    .step (9948169/10000000) (9896060/10000000) (9790969/10000000) h4 (by norm_num [Q])
  have h6 : Chain (1/46) 6 (9999865/10000000) :=
    .step (9990885/10000000) (9981761/10000000) (9963488/10000000) h5 (by norm_num [Q])
  exact ⟨_, h6, by norm_num⟩

#print axioms cert46

theorem cert45 : Certificate (1/45) 7 := by
  have h0 : Chain (1/45) 0 (9887626/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/45) 1 (9892439/10000000) :=
    .step (9773899/10000000) (9541920/10000000) (9055725/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/45) 2 (9902783/10000000) :=
    .step (9783642/10000000) (9561935/10000000) (9098508/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/45) 3 (9922829/10000000) :=
    .step (9804563/10000000) (9604819/10000000) (9189589/10000000) h2 (by norm_num [Q])
  have h4 : Chain (1/45) 4 (9953923/10000000) :=
    .step (9845033/10000000) (9687426/10000000) (9362976/10000000) h3 (by norm_num [Q])
  have h5 : Chain (1/45) 5 (9984829/10000000) :=
    .step (9907627/10000000) (9814351/10000000) (9624839/10000000) h4 (by norm_num [Q])
  have h6 : Chain (1/45) 6 (9998473/10000000) :=
    .step (9969634/10000000) (9939174/10000000) (9877964/10000000) h5 (by norm_num [Q])
  have h7 : Chain (1/45) 7 (9999985/10000000) :=
    .step (9996945/10000000) (9993889/10000000) (9987774/10000000) h6 (by norm_num [Q])
  exact ⟨_, h7, by norm_num⟩

#print axioms cert45

theorem chain44 : Chain (1/44) 8 (9999873/10000000) := by
  have h0 : Chain (1/44) 0 (9885042/10000000) := .start (by norm_num) (by norm_num [Q])
  have h1 : Chain (1/44) 1 (9886606/10000000) :=
    .step (9768666/10000000) (9531159/10000000) (9032647/10000000) h0 (by norm_num [Q])
  have h2 : Chain (1/44) 2 (9890161/10000000) :=
    .step (9771834/10000000) (9537675/10000000) (9046627/10000000) h1 (by norm_num [Q])
  have h3 : Chain (1/44) 3 (9897971/10000000) :=
    .step (9779032/10000000) (9552469/10000000) (9078296/10000000) h2 (by norm_num [Q])
  have h4 : Chain (1/44) 4 (9913865/10000000) :=
    .step (9794834/10000000) (9584892/10000000) (9147363/10000000) h3 (by norm_num [Q])
  have h5 : Chain (1/44) 5 (9941213/10000000) :=
    .step (9826948/10000000) (9650566/10000000) (9285927/10000000) h4 (by norm_num [Q])
  have h6 : Chain (1/44) 6 (9974504/10000000) :=
    .step (9882067/10000000) (9762639/10000000) (9518754/10000000) h5 (by norm_num [Q])
  have h7 : Chain (1/44) 7 (9995582/10000000) :=
    .step (9948941/10000000) (9897613/10000000) (9794110/10000000) h6 (by norm_num [Q])
  have h8 : Chain (1/44) 8 (9999873/10000000) :=
    .step (9991162/10000000) (9982316/10000000) (9964600/10000000) h7 (by norm_num [Q])
  exact h8

theorem cert44 : Certificate (1/44) 8 := ⟨_, chain44, by norm_num⟩

#print axioms chain44
#print axioms cert44

end YangMills.PurityGap.Exchange
