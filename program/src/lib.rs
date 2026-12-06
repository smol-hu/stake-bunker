use pinocchio::{entrypoint, error::ProgramError, AccountView, Address, ProgramResult};

pub mod error;
pub mod processor;
pub mod state;

pub use error::BunkerError;

entrypoint!(process_instruction);

pub fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    instruction_data: &[u8],
) -> ProgramResult {
    let (tag, data) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    match tag {
        0 => processor::setup::init_bunker(program_id, accounts, data),
        1 => processor::setup::add_key(program_id, accounts, data),
        2 => processor::setup::finalize(program_id, accounts, data),
        3 => processor::vote::propose(program_id, accounts, data),
        4 => processor::vote::approve(program_id, accounts, data),
        5 => processor::execute::execute(program_id, accounts, data),
        6 => processor::execute::execute_with_sigs(program_id, accounts, data),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
