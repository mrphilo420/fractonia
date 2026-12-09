import Transversality.CyclotomicPrimeTransfer

/-!
# One-file checks for the transversality formalization

Run with:

```sh
cd lean
lake env lean ../examples/Check.lean
```
-/

open NumberField

#check Transversality.cyclotomic_prime_valuation
#check Transversality.cyclotomic_prime_valuation_numberField
#check NumberField.idealVal_algebraMap
#check NumberField.idealVal_algebraMap_lt
