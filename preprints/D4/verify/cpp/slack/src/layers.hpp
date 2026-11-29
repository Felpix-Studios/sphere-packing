// The 000 and 001 layer machinery shared by the stages: restricted_000.py, restricted_slabs.py, marked_layers.py,
// changed_witness.py (exact_row), allocation.py, price_allocation.components, fund_joint.py, followup.py (paired_marks),
// contact_run.py and assemble_sign.py. Python names are in the comments of each definition.
#pragma once
#include "stage_model.hpp"

namespace d4s {

extern const Key3 NEAR_KEY;    // restricted_000.KEY = restricted_slabs.NEAR = (0, 0, 0)
extern const Key3 MIXED_KEY;   // restricted_slabs.MIXED = (0, 0, 1)

// allocation.allocate(shares): {key: (w, w, w)} with the exact incidence check
std::map<Key3, std::array<Q, 3>> allocate(const std::vector<Q>& shares);

// restricted_000.incidence()
js::Value incidence();
long comb_long(long n, long k);

// restricted_slabs.prepare(old): (loaded, floors, tables, cases, base, weights, counts, census)
struct Prepared {
    std::unique_ptr<Model> model;
    Floors floors;
    Tables tables;
    std::vector<Case> near_cases, mixed_cases;
    std::map<Key3, Q> base;
    std::map<Key3, std::array<Q, 3>> weights;
    std::map<Key3, long> counts;
    js::Value census;
};
std::unique_ptr<Prepared> prepare(const js::Value& old);

// changed_witness: contact, verify_point, exact_row, evaluate. A row is a JSON object with Fractions as strings.
js::Value exact_row(Model& model, const Floors& floors, const Key3& key, const Pt3& angles, const Pt3& radii, const std::string& source);
Q row_evaluate(const js::Value& row, const std::vector<Q>& shares);
// price_allocation.components
js::Value components(Model& model, const Floors& floors, const Key3& key, const Pt3& angles, const Pt3& radii);

// marked_layers.py
js::Value layer_counts();
js::Value layer_price(Prepared& prepared, const Q& paid);   // {2: row, 3: row} as a JSON object with keys "2" and "3"
std::vector<Case> cases_for(Prepared& prepared, int marked);
Q layer_credit(const js::Value& rows, const Q& paid);

// fund_joint.py
class Joint;
Tables tables22(const Joint& joint, Prepared& prepared, const js::Value& near_rows, const js::Value& mixed_rows, bool replay);
std::map<Key3, Q> previous_bonuses(const Joint& joint);
Q credit_22(const Joint& joint, const Prepared& prepared, const std::vector<js::Value>& rows);

// followup.paired_marks(near, mixed, rows, paid)
js::Value paired_marks(const Q& near, const Q& mixed, const js::Value& rows, const Q& paid);

// contact_run.py
struct Existing {
    js::Value stage, author;
    js::Value proofs;
};
Existing existing();
// contact_run.assemble_update(...): the dictionary {global, old_density_interval, new_density_interval, step_gain_interval, added22}
js::Value assemble_update(const Joint& joint, const Prepared& prepared, const js::Value& author, const js::Value& proofs, const js::Value& improved,
                          const Q& layers_credit = Q(0));
js::Value dbracket_json(const std::vector<std::string>& v);

// assemble_sign.py
struct SignContext {
    std::unique_ptr<Joint> joint;
    std::unique_ptr<Prepared> prepared;
    js::Value author, proofs, parent;
    Q paid_total;
};
SignContext parent_context();
// assemble_sign.passage(context, layers, table=None, enhanced=False, edge_floor=38, profile=None); `layers` is a JSON array
js::Value sign_passage(SignContext& context, const js::Value& layers, bool enhanced, long edge_floor = 38,
                       const std::map<long, std::pair<long, long>>* profile = nullptr);

}  // namespace d4s

namespace d4s {

// ---------------------------------------------------------------- contacts stage (followup.py replay and what it imports)
// fund_joint.contact_cases(loaded, floors, factors, CONTACT_REFINED): the cases and the drop proof (JSON list)
std::vector<Case> contact_cases(Model& model, const Floors& floors, const std::array<Q, 3>& factors, js::Value& drops, bool refined = true);
// marked_layers.prove_layer
js::Value prove_layer(Prepared& prepared, const Tables& tables, const std::vector<Case>& cases, int marked, const Q& paid, const Q& extra);
// contact_run.witness
js::Value contact_witness(Prepared& prepared);
// followup.run(output, replay=True, prior_name="after-3"); returns the line the Python prints
std::string contacts_run(const std::string& output);

}  // namespace d4s

namespace d4s {
// residuals stage: replay_joint.run(out, contact-next-1/result.json); returns the line the Python prints
std::string residuals_run(const std::string& output);
}  // namespace d4s

namespace d4s {
// uniform_23 / coupled_stage pieces used by rank_joint.price (public wrappers over replay_joint.cpp)
struct Credit23 {
    Q uniform;
    std::map<std::pair<std::string, std::vector<int>>, Q> floors;   // counts_and_credit floors by (kind, key)
};
Credit23 uniform_credit23(const Joint& joint, Model& loaded, const js::Value& uniform_rows);   // counts_and_credit(rows, witnesses_23(joint, loaded))
Q marked_credit23(const js::Value& marked_rows, const Credit23& credit, const js::Value& census);   // coupled_stage.marked_credit
std::pair<Q, js::Value> verify23_public(const Joint& joint, const js::Value& source);            // replay_joint.verify23
}  // namespace d4s
