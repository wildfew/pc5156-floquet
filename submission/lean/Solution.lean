import ConcreteFamily

/-- Qubits with two-body interactions have no uniform sublinear frequency threshold. -/
theorem no_uniform_sublinear_threshold_qubits_two_body :
    ¬ PC005156.UniformSublinearThreshold 2 2 :=
  PC005156.negativeTarget_of_resonantTangentDrives PC005156.resonantTangentDriveFamily

theorem no_uniform_sublinear_threshold_all_dimensions :
    ¬ ∀ (d k : ℕ), 0 < d → PC005156.UniformSublinearThreshold d k :=
  PC005156.universalNegativeTarget_of_negativeTarget no_uniform_sublinear_threshold_qubits_two_body

#print axioms no_uniform_sublinear_threshold_qubits_two_body
#print axioms no_uniform_sublinear_threshold_all_dimensions
